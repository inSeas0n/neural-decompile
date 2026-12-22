use crate::{
    compute_expr_cost, find_rule_in_flat, render_plain_flat, MathCost, MathLang,
};
use egg::{
    BackoffScheduler, EGraph, Extractor, Id, Language, Pattern, RecExpr, Rewrite, Runner, Searcher,
    Symbol, Var,
};
use serde::Serialize;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Pos,
    NonNeg,
    Unknown,
}

pub struct SignCtx {
    pub pos_vars: HashSet<String>,
    pub nonneg_vars: HashSet<String>,
}

impl SignCtx {
    pub fn new(nonneg_vars: &[String], pos_vars: &[String]) -> Self {
        let pos: HashSet<String> = pos_vars.iter().cloned().collect();
        let mut nn: HashSet<String> = nonneg_vars.iter().cloned().collect();
        for v in &pos {
            nn.insert(v.clone());
        }
        Self {
            pos_vars: pos,
            nonneg_vars: nn,
        }
    }

    pub fn eval_expr(&self, expr: &RecExpr<MathLang>) -> (Sign, Vec<String>) {
        let nodes = expr.as_ref();
        if nodes.is_empty() {
            return (Sign::Unknown, Vec::new());
        }
        let mut conds: BTreeSet<String> = BTreeSet::new();
        let sign = self.eval_node(nodes, Id::from(nodes.len() - 1), &mut conds);
        (sign, conds.into_iter().collect())
    }

    fn eval_node(
        &self,
        nodes: &[MathLang],
        id: Id,
        conds: &mut BTreeSet<String>,
    ) -> Sign {
        match &nodes[usize::from(id)] {
            MathLang::Num(n) => {
                if *n > 0 {
                    Sign::Pos
                } else if *n == 0 {
                    Sign::NonNeg
                } else {
                    Sign::Unknown
                }
            }
            MathLang::Rat([p, q]) => {
                let mut cp = BTreeSet::new();
                let mut cq = BTreeSet::new();
                let sp = self.eval_node(nodes, *p, &mut cp);
                let sq = self.eval_node(nodes, *q, &mut cq);
                if sq == Sign::Pos {
                    match sp {
                        Sign::Pos => {
                            conds.extend(cp);
                            conds.extend(cq);
                            Sign::Pos
                        }
                        Sign::NonNeg => {
                            conds.extend(cp);
                            conds.extend(cq);
                            Sign::NonNeg
                        }
                        Sign::Unknown => Sign::Unknown,
                    }
                } else {
                    Sign::Unknown
                }
            }
            MathLang::Symbol(sym) => {
                let name = sym.as_str();
                if self.pos_vars.contains(name) {
                    conds.insert(format!("pos({})", name));
                    Sign::Pos
                } else if self.nonneg_vars.contains(name) {
                    conds.insert(format!("nonneg({})", name));
                    Sign::NonNeg
                } else {
                    Sign::Unknown
                }
            }
            MathLang::Sq(_) | MathLang::Abs(_) | MathLang::Frob2(_) => Sign::NonNeg,
            MathLang::Inv(a) => {
                let mut ca = BTreeSet::new();
                let sa = self.eval_node(nodes, *a, &mut ca);
                if sa == Sign::Pos {
                    conds.extend(ca);
                    Sign::Pos
                } else {
                    Sign::Unknown
                }
            }
            MathLang::Add([a, b]) => {
                let mut ca = BTreeSet::new();
                let mut cb = BTreeSet::new();
                let sa = self.eval_node(nodes, *a, &mut ca);
                let sb = self.eval_node(nodes, *b, &mut cb);
                match (sa, sb) {
                    (Sign::Pos, Sign::Pos)
                    | (Sign::Pos, Sign::NonNeg)
                    | (Sign::NonNeg, Sign::Pos) => {
                        conds.extend(ca);
                        conds.extend(cb);
                        Sign::Pos
                    }
                    (Sign::NonNeg, Sign::NonNeg) => {
                        conds.extend(ca);
                        conds.extend(cb);
                        Sign::NonNeg
                    }
                    _ => Sign::Unknown,
                }
            }
            MathLang::Mul([a, b]) => {
                let mut ca = BTreeSet::new();
                let mut cb = BTreeSet::new();
                let sa = self.eval_node(nodes, *a, &mut ca);
                let sb = self.eval_node(nodes, *b, &mut cb);
                match (sa, sb) {
                    (Sign::Pos, Sign::Pos) => {
                        conds.extend(ca);
                        conds.extend(cb);
                        Sign::Pos
                    }
                    (Sign::Pos, Sign::NonNeg)
                    | (Sign::NonNeg, Sign::Pos)
                    | (Sign::NonNeg, Sign::NonNeg) => {
                        conds.extend(ca);
                        conds.extend(cb);
                        Sign::NonNeg
                    }
                    _ => Sign::Unknown,
                }
            }
            MathLang::Div([a, b]) => {
                let mut ca = BTreeSet::new();
                let mut cb = BTreeSet::new();
                let sa = self.eval_node(nodes, *a, &mut ca);
                let sb = self.eval_node(nodes, *b, &mut cb);
                if sb == Sign::Pos {
                    match sa {
                        Sign::Pos => {
                            conds.extend(ca);
                            conds.extend(cb);
                            Sign::Pos
                        }
                        Sign::NonNeg => {
                            conds.extend(ca);
                            conds.extend(cb);
                            Sign::NonNeg
                        }
                        Sign::Unknown => Sign::Unknown,
                    }
                } else {
                    Sign::Unknown
                }
            }
            MathLang::Pow([a, e]) => match &nodes[usize::from(*e)] {
                MathLang::Num(k) if *k >= 0 && *k % 2 == 0 => Sign::NonNeg,
                MathLang::Num(k) if *k >= 0 => {
                    let mut ca = BTreeSet::new();
                    let sa = self.eval_node(nodes, *a, &mut ca);
                    if sa != Sign::Unknown {
                        conds.extend(ca);
                    }
                    sa
                }
                _ => Sign::Unknown,
            },
            _ => Sign::Unknown,
        }
    }
}

#[derive(Clone, Debug)]
struct PreorderEdge {
    src_expr: RecExpr<MathLang>,
    dst_expr: RecExpr<MathLang>,
    src_id: Id,
    dst_id: Id,
    rule: String,
    side_conditions: Vec<String>,
}

#[derive(Serialize, Debug, Clone)]
pub struct PreorderStepOut {
    pub relation: String,
    pub rule: String,
    pub direction: String,
    pub lhs: String,
    pub rhs: String,
    pub side_conditions: Vec<String>,
}

#[derive(Serialize, Debug)]
pub struct PreorderResponse {
    pub mode: String,
    pub lhs_expr: String,
    pub rhs_expr: String,
    pub proved: bool,
    pub reason: String,
    pub saturated: bool,
    pub egraph_nodes: usize,
    pub egraph_classes: usize,
    pub preorder_edges: usize,
    pub side_conditions: Vec<String>,
    pub steps: Vec<PreorderStepOut>,
}

pub struct PreorderConfig<'a> {
    pub lhs_expr: &'a RecExpr<MathLang>,
    pub target_expr: Option<&'a RecExpr<MathLang>>,
    pub direction: &'a str,
    pub nonneg_vars: &'a [String],
    pub pos_vars: &'a [String],
    pub assumptions: &'a [String],
    pub eq_rules: &'a [Rewrite<MathLang, ()>],
    pub node_limit: usize,
    pub iter_limit: usize,
    pub time_limit_secs: f64,
    pub preorder_rounds: usize,
}

fn parse_le_assumption(s: &str) -> Result<(RecExpr<MathLang>, RecExpr<MathLang>), String> {
    let expr: RecExpr<MathLang> = s
        .parse()
        .map_err(|e| format!("failed to parse assumption '{}': {}", s, e))?;
    let nodes = expr.as_ref();
    let root = nodes
        .last()
        .ok_or_else(|| format!("empty assumption '{}'", s))?;
    match root {
        MathLang::Le([a, b]) => Ok((extract_subexpr(nodes, *a), extract_subexpr(nodes, *b))),
        _ => Err(format!(
            "assumption '{}' must have top-level `(le lhs rhs)`",
            s
        )),
    }
}

fn extract_subexpr(nodes: &[MathLang], id: Id) -> RecExpr<MathLang> {
    let mut out: Vec<MathLang> = Vec::new();
    let mut memo: HashMap<Id, Id> = HashMap::new();
    fn rec(
        nodes: &[MathLang],
        id: Id,
        out: &mut Vec<MathLang>,
        memo: &mut HashMap<Id, Id>,
    ) -> Id {
        if let Some(&mapped) = memo.get(&id) {
            return mapped;
        }
        let mapped_node = nodes[usize::from(id)]
            .clone()
            .map_children(|c| rec(nodes, c, out, memo));
        let new_id = Id::from(out.len());
        out.push(mapped_node);
        memo.insert(id, new_id);
        new_id
    }
    rec(nodes, id, &mut out, &mut memo);
    RecExpr::from(out)
}

fn build_sexpr(s: &str) -> Option<RecExpr<MathLang>> {
    s.parse().ok()
}

fn collect_pos_weight_candidates(
    target_expr: Option<&RecExpr<MathLang>>,
    sign_ctx: &SignCtx,
    pos_vars: &[String],
) -> Vec<(RecExpr<MathLang>, Vec<String>)> {
    let mut out: Vec<(RecExpr<MathLang>, Vec<String>)> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();

    for v in pos_vars {
        if let Some(ex) = build_sexpr(v) {
            let s = ex.to_string();
            if seen.insert(s) {
                out.push((ex, vec![format!("pos({})", v)]));
            }
        }
    }

    if let Some(tgt) = target_expr {
        let nodes = tgt.as_ref();
        for (i, node) in nodes.iter().enumerate() {
            if let MathLang::Div([_, denom]) = node {
                let sub = extract_subexpr(nodes, *denom);
                let (sgn, conds) = sign_ctx.eval_expr(&sub);
                if sgn == Sign::Pos {
                    let s = sub.to_string();
                    if seen.insert(s) {
                        out.push((sub, conds));
                    }
                }
            }
            if let MathLang::Inv(inner) = node {
                let sub = extract_subexpr(nodes, *inner);
                let (sgn, conds) = sign_ctx.eval_expr(&sub);
                if sgn == Sign::Pos {
                    let s = sub.to_string();
                    if seen.insert(s) {
                        out.push((sub, conds));
                    }
                }
            }
            if let MathLang::Rat([_, _]) = node {
                let sub = extract_subexpr(nodes, Id::from(i));
                let (sgn, conds) = sign_ctx.eval_expr(&sub);
                if sgn == Sign::Pos {
                    let s = sub.to_string();
                    if seen.insert(s) {
                        out.push((sub, conds));
                    }
                }
            }
        }
    }
    out
}

fn run_eq_pass(
    egraph: EGraph<MathLang, ()>,
    eq_rules: &[Rewrite<MathLang, ()>],
    node_limit: usize,
    iter_limit: usize,
    rem_time: Duration,
) -> (EGraph<MathLang, ()>, bool) {
    let scheduler = BackoffScheduler::default()
        .with_initial_match_limit(64)
        .with_ban_length(5);
    let runner = Runner::default()
        .with_explanations_enabled()
        .with_explanation_length_optimization()
        .with_egraph(egraph)
        .with_node_limit(node_limit)
        .with_iter_limit(iter_limit)
        .with_time_limit(rem_time.max(Duration::from_millis(20)))
        .with_scheduler(scheduler)
        .run(eq_rules);
    let sat = matches!(runner.stop_reason, Some(egg::StopReason::Saturated));
    (runner.egraph, sat)
}

fn is_reachable(
    egraph: &EGraph<MathLang, ()>,
    edges: &[PreorderEdge],
    start: Id,
    goal: Id,
) -> bool {
    let s = egraph.find(start);
    let g = egraph.find(goal);
    if s == g {
        return true;
    }
    let mut adj: HashMap<Id, Vec<Id>> = HashMap::new();
    for e in edges {
        let u = egraph.find(e.src_id);
        let v = egraph.find(e.dst_id);
        if u != v {
            adj.entry(u).or_default().push(v);
        }
    }
    let mut visited: HashSet<Id> = HashSet::new();
    let mut q: VecDeque<Id> = VecDeque::new();
    visited.insert(s);
    q.push_back(s);
    while let Some(cur) = q.pop_front() {
        if let Some(nbrs) = adj.get(&cur) {
            for &nxt in nbrs {
                if nxt == g {
                    return true;
                }
                if visited.insert(nxt) {
                    q.push_back(nxt);
                }
            }
        }
    }
    false
}

fn bfs_edge_path(
    egraph: &EGraph<MathLang, ()>,
    edges: &[PreorderEdge],
    start: Id,
    goal: Id,
) -> Option<Vec<usize>> {
    let s = egraph.find(start);
    let g = egraph.find(goal);
    if s == g {
        return Some(Vec::new());
    }
    let mut adj: HashMap<Id, Vec<(Id, usize)>> = HashMap::new();
    for (idx, e) in edges.iter().enumerate() {
        let u = egraph.find(e.src_id);
        let v = egraph.find(e.dst_id);
        if u != v {
            adj.entry(u).or_default().push((v, idx));
        }
    }
    let mut visited: HashSet<Id> = HashSet::new();
    let mut parent: HashMap<Id, (Id, usize)> = HashMap::new();
    let mut q: VecDeque<Id> = VecDeque::new();
    visited.insert(s);
    q.push_back(s);
    while let Some(cur) = q.pop_front() {
        if let Some(nbrs) = adj.get(&cur) {
            for &(nxt, edge_idx) in nbrs {
                if visited.insert(nxt) {
                    parent.insert(nxt, (cur, edge_idx));
                    if nxt == g {
                        let mut path = Vec::new();
                        let mut node = g;
                        while node != s {
                            let (prev, eidx) = parent[&node];
                            path.push(eidx);
                            node = prev;
                        }
                        path.reverse();
                        return Some(path);
                    }
                    q.push_back(nxt);
                }
            }
        }
    }
    None
}

fn collect_eq_steps(
    egraph: &mut EGraph<MathLang, ()>,
    from_expr: &RecExpr<MathLang>,
    to_expr: &RecExpr<MathLang>,
) -> Vec<PreorderStepOut> {
    if from_expr.to_string() == to_expr.to_string() {
        return Vec::new();
    }
    let mut explanation = egraph.explain_equivalence(from_expr, to_expr);
    let flat_terms = explanation.make_flat_explanation();
    let mut steps = Vec::new();
    if flat_terms.len() <= 1 {
        return steps;
    }
    let mut prev_term = render_plain_flat(&flat_terms[0]);
    for ft in flat_terms.iter().skip(1) {
        let (rule, direction) =
            find_rule_in_flat(ft).unwrap_or_else(|| ("congruence".to_string(), "fwd".to_string()));
        let cur_term = render_plain_flat(ft);
        if cur_term != prev_term {
            steps.push(PreorderStepOut {
                relation: "=".to_string(),
                rule,
                direction,
                lhs: prev_term.clone(),
                rhs: cur_term.clone(),
                side_conditions: Vec::new(),
            });
            prev_term = cur_term;
        }
    }
    steps
}

fn add_edge_dedup(
    egraph: &mut EGraph<MathLang, ()>,
    edges: &mut Vec<PreorderEdge>,
    seen_pairs: &mut HashSet<(Id, Id)>,
    src_expr: RecExpr<MathLang>,
    dst_expr: RecExpr<MathLang>,
    rule: String,
    side_conditions: Vec<String>,
    max_edges: usize,
) -> bool {
    if edges.len() >= max_edges {
        return false;
    }
    let src_id = egraph.add_expr(&src_expr);
    let dst_id = egraph.add_expr(&dst_expr);
    let sc = egraph.find(src_id);
    let dc = egraph.find(dst_id);
    if sc == dc {
        return false;
    }
    if !seen_pairs.insert((sc, dc)) {
        return false;
    }
    edges.push(PreorderEdge {
        src_expr,
        dst_expr,
        src_id: sc,
        dst_id: dc,
        rule,
        side_conditions,
    });
    true
}

fn merge_conds(a: &[String], b: &[String]) -> Vec<String> {
    let mut set: BTreeSet<String> = BTreeSet::new();
    for x in a {
        set.insert(x.clone());
    }
    for x in b {
        set.insert(x.clone());
    }
    set.into_iter().collect()
}

pub fn run_preorder_saturation(cfg: PreorderConfig<'_>) -> Result<PreorderResponse, String> {
    let start_time = Instant::now();
    let total_budget = Duration::from_secs_f64(cfg.time_limit_secs.clamp(0.05, 10.0));
    let node_limit = cfg.node_limit.min(5_000);
    let iter_limit = cfg.iter_limit.min(12);
    let rounds = cfg.preorder_rounds.clamp(1, 6);
    let max_edges: usize = 3_000;

    let sign_ctx = SignCtx::new(cfg.nonneg_vars, cfg.pos_vars);
    let pos_weights = collect_pos_weight_candidates(cfg.target_expr, &sign_ctx, cfg.pos_vars);

    let mut egraph: EGraph<MathLang, ()> = EGraph::default()
        .with_explanations_enabled()
        .with_explanation_length_optimization();

    let lhs_id = egraph.add_expr(cfg.lhs_expr);
    let target_id = cfg.target_expr.map(|t| egraph.add_expr(t));
    let zero_expr: RecExpr<MathLang> = "0".parse().unwrap();
    let zero_id = egraph.add_expr(&zero_expr);

    let mut edges: Vec<PreorderEdge> = Vec::new();
    let mut seen_pairs: HashSet<(Id, Id)> = HashSet::new();

    for asm_str in cfg.assumptions {
        let (a_lhs, a_rhs) = parse_le_assumption(asm_str)?;
        let cond_label = format!("assumption({})", asm_str);
        add_edge_dedup(
            &mut egraph,
            &mut edges,
            &mut seen_pairs,
            a_lhs,
            a_rhs,
            "assumption".to_string(),
            vec![cond_label],
            max_edges,
        );
    }

    // Compile static egg::Pattern searchers once
    let pat_sq: Pattern<MathLang> = "(sq ?a)".parse().unwrap();
    let pat_abs: Pattern<MathLang> = "(abs ?a)".parse().unwrap();
    let pat_abs_add: Pattern<MathLang> = "(abs (+ ?a ?b))".parse().unwrap();
    let pat_abs_sub: Pattern<MathLang> = "(abs (- ?a ?b))".parse().unwrap();
    let pat_young: Pattern<MathLang> = "(* 2 (* ?a ?b))".parse().unwrap();
    let pat_young_neg: Pattern<MathLang> = "(neg (* 2 (* ?a ?b)))".parse().unwrap();
    let pat_mul_ab: Pattern<MathLang> = "(* ?a ?b)".parse().unwrap();
    let pat_cs2: Pattern<MathLang> = "(sq (+ (* ?a ?c) (* ?b ?d)))".parse().unwrap();
    let pat_cs3: Pattern<MathLang> =
        "(sq (+ (+ (* ?a ?d) (* ?b ?e)) (* ?c ?f)))".parse().unwrap();
    let pat_amgm3: Pattern<MathLang> = "(+ (+ (* ?a ?b) (* ?b ?c)) (* ?c ?a))".parse().unwrap();
    let pat_quad2: Pattern<MathLang> =
        "(+ (+ (* ?a (sq ?x)) (* 2 (* ?b (* ?x ?y)))) (* ?c (sq ?y)))"
            .parse()
            .unwrap();
    let pat_add: Pattern<MathLang> = "(+ ?x ?y)".parse().unwrap();
    let pat_sub: Pattern<MathLang> = "(- ?x ?y)".parse().unwrap();

    let va: Var = "?a".parse().unwrap();
    let vb: Var = "?b".parse().unwrap();
    let vc: Var = "?c".parse().unwrap();
    let vd: Var = "?d".parse().unwrap();
    let ve: Var = "?e".parse().unwrap();
    let vf: Var = "?f".parse().unwrap();
    let vx: Var = "?x".parse().unwrap();
    let vy: Var = "?y".parse().unwrap();

    let mut last_saturated = false;

    for round in 0..rounds {
        let elapsed = start_time.elapsed();
        if elapsed >= total_budget {
            break;
        }
        let rem = total_budget.saturating_sub(elapsed);
        // Keep per-round equational saturation modest so AC-commutativity never starves
        // preorder rule rounds.
        let eq_budget_nodes = (egraph.total_size() + 350).min(node_limit);
        let eq_iters = if round == 0 {
            iter_limit.min(3)
        } else {
            iter_limit.min(2)
        };
        if egraph.total_size() < node_limit {
            let (eg_next, sat) = run_eq_pass(
                egraph,
                cfg.eq_rules,
                eq_budget_nodes,
                eq_iters,
                rem.min(Duration::from_millis(350)),
            );
            egraph = eg_next;
            last_saturated = sat;
        }

        // Refresh canonical class IDs on existing edges and rebuild seen_pairs
        seen_pairs.clear();
        for e in &mut edges {
            e.src_id = egraph.find(e.src_id);
            e.dst_id = egraph.find(e.dst_id);
            seen_pairs.insert((e.src_id, e.dst_id));
        }

        // Early stop if target already proved!
        if let Some(tid) = target_id {
            if is_reachable(&egraph, &edges, lhs_id, tid) {
                break;
            }
        }

        if edges.len() >= max_edges {
            break;
        }

        // Extract best representative per e-class once for this round
        let extractor = Extractor::new(&egraph, MathCost);
        let best_of = |id: Id| -> RecExpr<MathLang> { extractor.find_best(id).1 };

        let mut pending: Vec<(RecExpr<MathLang>, RecExpr<MathLang>, String, Vec<String>)> =
            Vec::new();

        // 1. SOS nonnegativity: 0 <= (sq a)
        for m in pat_sq.search(&egraph) {
            for subst in m.substs.iter().take(4) {
                let a = best_of(subst[va]);
                if let Some(sq_a) = build_sexpr(&format!("(sq {})", a)) {
                    pending.push((
                        zero_expr.clone(),
                        sq_a,
                        "sq-nonneg".to_string(),
                        Vec::new(),
                    ));
                }
            }
        }

        // 2. Abs bounds: 0 <= (abs a), a <= (abs a), (neg a) <= (abs a)
        for m in pat_abs.search(&egraph) {
            for subst in m.substs.iter().take(4) {
                let a = best_of(subst[va]);
                if let Some(abs_a) = build_sexpr(&format!("(abs {})", a)) {
                    pending.push((
                        zero_expr.clone(),
                        abs_a.clone(),
                        "abs-nonneg".to_string(),
                        Vec::new(),
                    ));
                    pending.push((
                        a.clone(),
                        abs_a.clone(),
                        "le-abs-self".to_string(),
                        Vec::new(),
                    ));
                    if let Some(neg_a) = build_sexpr(&format!("(neg {})", a)) {
                        pending.push((neg_a, abs_a, "neg-le-abs".to_string(), Vec::new()));
                    }
                }
            }
        }

        // 3. Triangle inequalities: (abs (+ a b)) <= (+ (abs a) (abs b)) and sub variant
        for m in pat_abs_add.search(&egraph) {
            for subst in m.substs.iter().take(6) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                if let (Some(src), Some(dst)) = (
                    build_sexpr(&format!("(abs (+ {} {}))", a, b)),
                    build_sexpr(&format!("(+ (abs {}) (abs {}))", a, b)),
                ) {
                    pending.push((src, dst, "abs-triangle".to_string(), Vec::new()));
                }
            }
        }
        for m in pat_abs_sub.search(&egraph) {
            for subst in m.substs.iter().take(6) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                if let (Some(src), Some(dst)) = (
                    build_sexpr(&format!("(abs (- {} {}))", a, b)),
                    build_sexpr(&format!("(+ (abs {}) (abs {}))", a, b)),
                ) {
                    pending.push((src, dst, "abs-sub-triangle".to_string(), Vec::new()));
                }
            }
        }

        // 4. Young / AM-GM (`2*a*b <= a^2 + b^2`) & Weighted Young (`2*a*b <= eps*a^2 + (1/eps)*b^2`)
        for m in pat_young.search(&egraph) {
            for subst in m.substs.iter().take(8) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                let src_s = format!("(* 2 (* {} {}))", a, b);
                if let Some(src) = build_sexpr(&src_s) {
                    if let Some(dst) = build_sexpr(&format!("(+ (sq {}) (sq {}))", a, b)) {
                        pending.push((src.clone(), dst, "young-2ab".to_string(), Vec::new()));
                    }
                    for (eps_ex, eps_conds) in &pos_weights {
                        if let Some(dst_w) = build_sexpr(&format!(
                            "(+ (* {} (sq {})) (* (/ 1 {}) (sq {})))",
                            eps_ex, a, eps_ex, b
                        )) {
                            pending.push((
                                src.clone(),
                                dst_w,
                                "weighted-young".to_string(),
                                eps_conds.clone(),
                            ));
                        }
                    }
                }
            }
        }
        for m in pat_young_neg.search(&egraph) {
            for subst in m.substs.iter().take(6) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                if let (Some(src), Some(dst)) = (
                    build_sexpr(&format!("(neg (* 2 (* {} {})))", a, b)),
                    build_sexpr(&format!("(+ (sq {}) (sq {}))", a, b)),
                ) {
                    pending.push((src, dst, "young-neg-2ab".to_string(), Vec::new()));
                }
            }
        }

        // 4b. Half-Young (`a*b <= (a^2 + b^2)/2`) only when target uses division or half-Young
        let target_has_div = cfg
            .target_expr
            .map(|t| t.as_ref().iter().any(|n| matches!(n, MathLang::Div(_) | MathLang::Rat(_))))
            .unwrap_or(false);
        if target_has_div {
            for m in pat_mul_ab.search(&egraph) {
                for subst in m.substs.iter().take(6) {
                    let a = best_of(subst[va]);
                    let b = best_of(subst[vb]);
                    // Avoid firing on numeric scalar multiplications like `2 * x`
                    let a_is_num = matches!(a.as_ref().last(), Some(MathLang::Num(_)));
                    let b_is_num = matches!(b.as_ref().last(), Some(MathLang::Num(_)));
                    if a_is_num || b_is_num {
                        continue;
                    }
                    if let (Some(src), Some(dst)) = (
                        build_sexpr(&format!("(* {} {})", a, b)),
                        build_sexpr(&format!("(/ (+ (sq {}) (sq {})) 2)", a, b)),
                    ) {
                        pending.push((src.clone(), dst, "young-ab-half".to_string(), Vec::new()));
                        for (eps_ex, eps_conds) in &pos_weights {
                            if let Some(dst_wh) = build_sexpr(&format!(
                                "(+ (* (/ {} 2) (sq {})) (* (/ 1 (* 2 {})) (sq {})))",
                                eps_ex, a, eps_ex, b
                            )) {
                                pending.push((
                                    src.clone(),
                                    dst_wh,
                                    "weighted-young-half".to_string(),
                                    eps_conds.clone(),
                                ));
                            }
                        }
                    }
                }
            }
        }

        // 5. Cauchy-Schwarz 2D & 3D
        for m in pat_cs2.search(&egraph) {
            for subst in m.substs.iter().take(6) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                let c = best_of(subst[vc]);
                let d = best_of(subst[vd]);
                if let (Some(src), Some(dst)) = (
                    build_sexpr(&format!("(sq (+ (* {} {}) (* {} {})))", a, c, b, d)),
                    build_sexpr(&format!(
                        "(* (+ (sq {}) (sq {})) (+ (sq {}) (sq {})))",
                        a, b, c, d
                    )),
                ) {
                    pending.push((src, dst, "cauchy-schwarz-2d".to_string(), Vec::new()));
                }
            }
        }
        for m in pat_cs3.search(&egraph) {
            for subst in m.substs.iter().take(6) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                let c = best_of(subst[vc]);
                let d = best_of(subst[vd]);
                let e = best_of(subst[ve]);
                let f = best_of(subst[vf]);
                if let (Some(src), Some(dst)) = (
                    build_sexpr(&format!(
                        "(sq (+ (+ (* {} {}) (* {} {})) (* {} {})))",
                        a, d, b, e, c, f
                    )),
                    build_sexpr(&format!(
                        "(* (+ (+ (sq {}) (sq {})) (sq {})) (+ (+ (sq {}) (sq {})) (sq {})))",
                        a, b, c, d, e, f
                    )),
                ) {
                    pending.push((src, dst, "cauchy-schwarz-3d".to_string(), Vec::new()));
                }
            }
        }

        // 6. 3-var AM-GM quadratic bound: a*b + b*c + c*a <= a^2 + b^2 + c^2
        for m in pat_amgm3.search(&egraph) {
            for subst in m.substs.iter().take(6) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                let c = best_of(subst[vc]);
                if let (Some(src), Some(dst)) = (
                    build_sexpr(&format!("(+ (+ (* {} {}) (* {} {})) (* {} {}))", a, b, b, c, c, a)),
                    build_sexpr(&format!("(+ (+ (sq {}) (sq {})) (sq {}))", a, b, c)),
                ) {
                    pending.push((src, dst, "amgm-3-sq".to_string(), Vec::new()));
                }
            }
        }

        // 7. Schur complement 2x2 PSD bound:
        //    For a > 0:
        //      ((c - b^2/a) * y^2) <= a*x^2 + 2*b*x*y + c*y^2   (unconditional for a > 0!)
        //    And if `b^2 <= a*c` (or `0 <= a*c - b^2`) holds via assumptions/edges:
        //      0 <= a*x^2 + 2*b*x*y + c*y^2  and  (b^2 / a) <= c!
        for m in pat_quad2.search(&egraph) {
            for subst in m.substs.iter().take(6) {
                let a = best_of(subst[va]);
                let b = best_of(subst[vb]);
                let c = best_of(subst[vc]);
                let x = best_of(subst[vx]);
                let y = best_of(subst[vy]);
                let (a_sgn, a_conds) = sign_ctx.eval_expr(&a);
                if a_sgn != Sign::Pos {
                    continue;
                }
                if let (Some(quad), Some(schur_lb)) = (
                    build_sexpr(&format!(
                        "(+ (+ (* {} (sq {})) (* 2 (* {} (* {} {})))) (* {} (sq {})))",
                        a, x, b, x, y, c, y
                    )),
                    build_sexpr(&format!("(* (- {} (/ (sq {}) {})) (sq {}))", c, b, a, y)),
                ) {
                    pending.push((
                        schur_lb,
                        quad.clone(),
                        "schur-2x2-lower".to_string(),
                        a_conds.clone(),
                    ));

                    // Check if Schur determinant condition b^2 <= a*c or 0 <= a*c - b^2 is provable
                    let b2_ex = build_sexpr(&format!("(sq {})", b));
                    let ac_ex = build_sexpr(&format!("(* {} {})", a, c));
                    let det_ex = build_sexpr(&format!("(- (* {} {}) (sq {}))", a, c, b));
                    let b2_le_ac = match (&b2_ex, &ac_ex) {
                        (Some(b2), Some(ac)) => {
                            match (egraph.lookup_expr(b2), egraph.lookup_expr(ac)) {
                                (Some(id1), Some(id2)) => is_reachable(&egraph, &edges, id1, id2),
                                _ => false,
                            }
                        }
                        _ => false,
                    };
                    let det_nonneg = match &det_ex {
                        Some(d) => match egraph.lookup_expr(d) {
                            Some(id_d) => is_reachable(&egraph, &edges, zero_id, id_d),
                            None => false,
                        },
                        None => false,
                    };
                    if b2_le_ac || det_nonneg {
                        let mut conds = a_conds.clone();
                        conds.push(format!("le((sq {}), (* {} {}))", b, a, c));
                        pending.push((
                            zero_expr.clone(),
                            quad,
                            "schur-2x2-psd".to_string(),
                            conds.clone(),
                        ));
                        if let Some(b2_div_a) = build_sexpr(&format!("(/ (sq {}) {})", b, a)) {
                            pending.push((b2_div_a, c, "schur-2x2-det".to_string(), conds));
                        }
                    }
                }
            }
        }

        // 8. Additive nonnegativity bounds: x <= x + y and x - y <= x when y >= 0
        for m in pat_add.search(&egraph) {
            for subst in m.substs.iter().take(4) {
                let x = best_of(subst[vx]);
                let y = best_of(subst[vy]);
                let (y_sgn, y_conds) = sign_ctx.eval_expr(&y);
                if matches!(y_sgn, Sign::Pos | Sign::NonNeg) {
                    if let Some(sum_xy) = build_sexpr(&format!("(+ {} {})", x, y)) {
                        pending.push((
                            x,
                            sum_xy,
                            "le-add-nonneg-right".to_string(),
                            y_conds,
                        ));
                    }
                }
            }
        }
        for m in pat_sub.search(&egraph) {
            for subst in m.substs.iter().take(4) {
                let x = best_of(subst[vx]);
                let y = best_of(subst[vy]);
                let (y_sgn, y_conds) = sign_ctx.eval_expr(&y);
                if matches!(y_sgn, Sign::Pos | Sign::NonNeg) {
                    if let Some(diff_xy) = build_sexpr(&format!("(- {} {})", x, y)) {
                        pending.push((
                            diff_xy,
                            x,
                            "sub-nonneg-le-self".to_string(),
                            y_conds,
                        ));
                    }
                }
            }
        }

        // Flush base preorder edges first so contextual lifting can propagate them in the same round!
        let mut added_any = false;
        for (src_ex, dst_ex, rule_nm, conds) in pending.drain(..) {
            if add_edge_dedup(
                &mut egraph,
                &mut edges,
                &mut seen_pairs,
                src_ex,
                dst_ex,
                rule_nm,
                conds,
                max_edges,
            ) {
                added_any = true;
            }
        }

        // Check early stop before contextual lifting
        if let Some(tid) = target_id {
            if is_reachable(&egraph, &edges, lhs_id, tid) {
                break;
            }
        }

        // 9. Monotone & anti-monotone contextual lifting over existing e-graph parent nodes
        // Recompute extractor after base edges were added.
        let extractor = Extractor::new(&egraph, MathCost);
        let best_of = |id: Id| -> RecExpr<MathLang> { extractor.find_best(id).1 };

        // Collect all canonical e-classes appearing inside `target_expr` so goal-relevant
        // edges are prioritized first during contextual lifting.
        let mut target_classes: HashSet<Id> = HashSet::new();
        if let Some(tid) = target_id {
            let mut stack = vec![egraph.find(tid)];
            while let Some(c) = stack.pop() {
                let cc = egraph.find(c);
                if target_classes.insert(cc) {
                    if let Some(cls) = egraph.classes().find(|cl| cl.id == cc) {
                        for n in cls.nodes.iter().take(8) {
                            for &ch in n.children() {
                                stack.push(egraph.find(ch));
                            }
                        }
                    }
                }
            }
        }

        let mut by_src: HashMap<Id, Vec<usize>> = HashMap::new();
        let mut by_dst: HashMap<Id, Vec<usize>> = HashMap::new();
        for (idx, e) in edges.iter().enumerate() {
            by_src.entry(egraph.find(e.src_id)).or_default().push(idx);
            by_dst.entry(egraph.find(e.dst_id)).or_default().push(idx);
        }
        if !target_classes.is_empty() {
            for vec in by_src.values_mut() {
                vec.sort_by_key(|&ei| {
                    let hit = target_classes.contains(&egraph.find(edges[ei].dst_id));
                    (!hit, ei)
                });
            }
            for vec in by_dst.values_mut() {
                vec.sort_by_key(|&ei| {
                    let hit = target_classes.contains(&egraph.find(edges[ei].src_id));
                    (!hit, ei)
                });
            }
        }

        for class in egraph.classes() {
            let mut emitted_in_class: usize = 0;
            for node in &class.nodes {
                if emitted_in_class >= 32 {
                    break;
                }
                let before_len = pending.len();
                match node {
                    MathLang::Add([a, b]) => {
                        let ca = egraph.find(*a);
                        let cb = egraph.find(*b);
                        let b_ex = best_of(cb);
                        if let Some(eidxs) = by_src.get(&ca) {
                            for &ei in eidxs.iter().take(16) {
                                let e = &edges[ei];
                                if let (Some(src), Some(dst)) = (
                                    build_sexpr(&format!("(+ {} {})", e.src_expr, b_ex)),
                                    build_sexpr(&format!("(+ {} {})", e.dst_expr, b_ex)),
                                ) {
                                    pending.push((
                                        src,
                                        dst,
                                        format!("add-mono-left:{}", e.rule),
                                        e.side_conditions.clone(),
                                    ));
                                }
                            }
                        }
                        let a_ex = best_of(ca);
                        if let Some(eidxs) = by_src.get(&cb) {
                            for &ei in eidxs.iter().take(16) {
                                let e = &edges[ei];
                                if let (Some(src), Some(dst)) = (
                                    build_sexpr(&format!("(+ {} {})", a_ex, e.src_expr)),
                                    build_sexpr(&format!("(+ {} {})", a_ex, e.dst_expr)),
                                ) {
                                    pending.push((
                                        src,
                                        dst,
                                        format!("add-mono-right:{}", e.rule),
                                        e.side_conditions.clone(),
                                    ));
                                }
                            }
                        }
                    }
                    MathLang::Sub([a, b]) => {
                        let ca = egraph.find(*a);
                        let cb = egraph.find(*b);
                        let b_ex = best_of(cb);
                        if let Some(eidxs) = by_src.get(&ca) {
                            for &ei in eidxs.iter().take(16) {
                                let e = &edges[ei];
                                if let (Some(src), Some(dst)) = (
                                    build_sexpr(&format!("(- {} {})", e.src_expr, b_ex)),
                                    build_sexpr(&format!("(- {} {})", e.dst_expr, b_ex)),
                                ) {
                                    pending.push((
                                        src,
                                        dst,
                                        format!("sub-mono-left:{}", e.rule),
                                        e.side_conditions.clone(),
                                    ));
                                }
                            }
                        }
                        let a_ex = best_of(ca);
                        if let Some(eidxs) = by_dst.get(&cb) {
                            for &ei in eidxs.iter().take(16) {
                                let e = &edges[ei];
                                // u <= v => a - v <= a - u (anti-monotone in second arg!)
                                if let (Some(src), Some(dst)) = (
                                    build_sexpr(&format!("(- {} {})", a_ex, e.dst_expr)),
                                    build_sexpr(&format!("(- {} {})", a_ex, e.src_expr)),
                                ) {
                                    pending.push((
                                        src,
                                        dst,
                                        format!("sub-antimono-right:{}", e.rule),
                                        e.side_conditions.clone(),
                                    ));
                                }
                            }
                        }
                    }
                    MathLang::Neg(a) => {
                        let ca = egraph.find(*a);
                        if let Some(eidxs) = by_dst.get(&ca) {
                            for &ei in eidxs.iter().take(16) {
                                let e = &edges[ei];
                                // u <= v => -v <= -u
                                if let (Some(src), Some(dst)) = (
                                    build_sexpr(&format!("(neg {})", e.dst_expr)),
                                    build_sexpr(&format!("(neg {})", e.src_expr)),
                                ) {
                                    pending.push((
                                        src,
                                        dst,
                                        format!("neg-antimono:{}", e.rule),
                                        e.side_conditions.clone(),
                                    ));
                                }
                            }
                        }
                    }
                    MathLang::Mul([a, b]) => {
                        let ca = egraph.find(*a);
                        let cb = egraph.find(*b);
                        let a_ex = best_of(ca);
                        let (a_sgn, a_conds) = sign_ctx.eval_expr(&a_ex);
                        if matches!(a_sgn, Sign::Pos | Sign::NonNeg) {
                            if let Some(eidxs) = by_src.get(&cb) {
                                for &ei in eidxs.iter().take(16) {
                                    let e = &edges[ei];
                                    if let (Some(src), Some(dst)) = (
                                        build_sexpr(&format!("(* {} {})", a_ex, e.src_expr)),
                                        build_sexpr(&format!("(* {} {})", a_ex, e.dst_expr)),
                                    ) {
                                        pending.push((
                                            src,
                                            dst,
                                            format!("mul-nonneg-left:{}", e.rule),
                                            merge_conds(&a_conds, &e.side_conditions),
                                        ));
                                    }
                                }
                            }
                        }
                        let b_ex = best_of(cb);
                        let (b_sgn, b_conds) = sign_ctx.eval_expr(&b_ex);
                        if matches!(b_sgn, Sign::Pos | Sign::NonNeg) {
                            if let Some(eidxs) = by_src.get(&ca) {
                                for &ei in eidxs.iter().take(16) {
                                    let e = &edges[ei];
                                    if let (Some(src), Some(dst)) = (
                                        build_sexpr(&format!("(* {} {})", e.src_expr, b_ex)),
                                        build_sexpr(&format!("(* {} {})", e.dst_expr, b_ex)),
                                    ) {
                                        pending.push((
                                            src,
                                            dst,
                                            format!("mul-nonneg-right:{}", e.rule),
                                            merge_conds(&b_conds, &e.side_conditions),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    MathLang::Div([a, b]) => {
                        let ca = egraph.find(*a);
                        let cb = egraph.find(*b);
                        let b_ex = best_of(cb);
                        let (b_sgn, b_conds) = sign_ctx.eval_expr(&b_ex);
                        if b_sgn == Sign::Pos {
                            if let Some(eidxs) = by_src.get(&ca) {
                                for &ei in eidxs.iter().take(16) {
                                    let e = &edges[ei];
                                    if let (Some(src), Some(dst)) = (
                                        build_sexpr(&format!("(/ {} {})", e.src_expr, b_ex)),
                                        build_sexpr(&format!("(/ {} {})", e.dst_expr, b_ex)),
                                    ) {
                                        pending.push((
                                            src,
                                            dst,
                                            format!("div-pos-left:{}", e.rule),
                                            merge_conds(&b_conds, &e.side_conditions),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                emitted_in_class += pending.len() - before_len;
            }
        }

        for (src_ex, dst_ex, rule_nm, conds) in pending {
            if add_edge_dedup(
                &mut egraph,
                &mut edges,
                &mut seen_pairs,
                src_ex,
                dst_ex,
                rule_nm,
                conds,
                max_edges,
            ) {
                added_any = true;
            }
        }

        if !added_any {
            break;
        }
    }

    // Final equational closure pass so newly inserted RHS nodes merge with target_expr if AC-equal
    let rem = total_budget.saturating_sub(start_time.elapsed());
    if rem > Duration::from_millis(20) {
        let final_budget = (egraph.total_size() + 300).min(node_limit + 600);
        let (eg_fin, sat) = run_eq_pass(
            egraph,
            cfg.eq_rules,
            final_budget,
            iter_limit.min(3),
            rem.min(Duration::from_millis(400)),
        );
        egraph = eg_fin;
        last_saturated = sat;
    }

    for e in &mut edges {
        e.src_id = egraph.find(e.src_id);
        e.dst_id = egraph.find(e.dst_id);
    }

    let total_nodes = egraph.total_size();
    let total_classes = egraph.number_of_classes();
    let total_edges = edges.len();

    // Goal-directed proof extraction when `target_expr` is supplied
    if let (Some(tgt_expr), Some(tid)) = (cfg.target_expr, target_id) {
        let path_opt = bfs_edge_path(&egraph, &edges, lhs_id, tid);
        if let Some(edge_path) = path_opt {
            let mut steps: Vec<PreorderStepOut> = Vec::new();
            let mut all_conds: BTreeSet<String> = BTreeSet::new();
            let mut cur_expr = cfg.lhs_expr.clone();

            for eidx in edge_path {
                let e = &edges[eidx];
                steps.extend(collect_eq_steps(&mut egraph, &cur_expr, &e.src_expr));
                for c in &e.side_conditions {
                    all_conds.insert(c.clone());
                }
                steps.push(PreorderStepOut {
                    relation: "<=".to_string(),
                    rule: e.rule.clone(),
                    direction: "fwd".to_string(),
                    lhs: e.src_expr.to_string(),
                    rhs: e.dst_expr.to_string(),
                    side_conditions: e.side_conditions.clone(),
                });
                cur_expr = e.dst_expr.clone();
            }
            steps.extend(collect_eq_steps(&mut egraph, &cur_expr, tgt_expr));

            return Ok(PreorderResponse {
                mode: "preorder".to_string(),
                lhs_expr: cfg.lhs_expr.to_string(),
                rhs_expr: tgt_expr.to_string(),
                proved: true,
                reason: "ok".to_string(),
                saturated: last_saturated,
                egraph_nodes: total_nodes,
                egraph_classes: total_classes,
                preorder_edges: total_edges,
                side_conditions: all_conds.into_iter().collect(),
                steps,
            });
        } else {
            return Ok(PreorderResponse {
                mode: "preorder".to_string(),
                lhs_expr: cfg.lhs_expr.to_string(),
                rhs_expr: tgt_expr.to_string(),
                proved: false,
                reason: "no_directed_preorder_path".to_string(),
                saturated: last_saturated,
                egraph_nodes: total_nodes,
                egraph_classes: total_classes,
                preorder_edges: total_edges,
                side_conditions: Vec::new(),
                steps: Vec::new(),
            });
        }
    }

    // Discovery mode (no target_expr): choose best reachable upper (or lower) bound
    let extractor = Extractor::new(&egraph, MathCost);
    let lhs_cls = egraph.find(lhs_id);
    let mut best_target_id: Option<Id> = None;
    let mut best_target_expr: Option<RecExpr<MathLang>> = None;
    let mut best_score = usize::MAX;

    let mut reachable: Vec<Id> = Vec::new();
    let mut visited: HashSet<Id> = HashSet::new();
    let mut q: VecDeque<Id> = VecDeque::new();
    visited.insert(lhs_cls);
    q.push_back(lhs_cls);

    let mut adj: HashMap<Id, Vec<Id>> = HashMap::new();
    for e in &edges {
        if cfg.direction == "lower" {
            adj.entry(e.dst_id).or_default().push(e.src_id);
        } else {
            adj.entry(e.src_id).or_default().push(e.dst_id);
        }
    }
    while let Some(cur) = q.pop_front() {
        if cur != lhs_cls {
            reachable.push(cur);
        }
        if let Some(nbrs) = adj.get(&cur) {
            for &nxt in nbrs {
                if visited.insert(nxt) {
                    q.push_back(nxt);
                }
            }
        }
    }

    for cid in reachable {
        let (_, ex) = extractor.find_best(cid);
        let c = compute_expr_cost(&ex);
        if c < best_score {
            best_score = c;
            best_target_id = Some(cid);
            best_target_expr = Some(ex);
        }
    }

    if let (Some(cid), Some(tex)) = (best_target_id, best_target_expr) {
        let (start_id, end_id, start_ex, end_ex) = if cfg.direction == "lower" {
            (cid, lhs_cls, tex.clone(), cfg.lhs_expr.clone())
        } else {
            (lhs_cls, cid, cfg.lhs_expr.clone(), tex.clone())
        };
        if let Some(edge_path) = bfs_edge_path(&egraph, &edges, start_id, end_id) {
            let mut steps: Vec<PreorderStepOut> = Vec::new();
            let mut all_conds: BTreeSet<String> = BTreeSet::new();
            let mut cur_expr = start_ex.clone();
            for eidx in edge_path {
                let e = &edges[eidx];
                steps.extend(collect_eq_steps(&mut egraph, &cur_expr, &e.src_expr));
                for c in &e.side_conditions {
                    all_conds.insert(c.clone());
                }
                steps.push(PreorderStepOut {
                    relation: "<=".to_string(),
                    rule: e.rule.clone(),
                    direction: "fwd".to_string(),
                    lhs: e.src_expr.to_string(),
                    rhs: e.dst_expr.to_string(),
                    side_conditions: e.side_conditions.clone(),
                });
                cur_expr = e.dst_expr.clone();
            }
            steps.extend(collect_eq_steps(&mut egraph, &cur_expr, &end_ex));
            return Ok(PreorderResponse {
                mode: "preorder".to_string(),
                lhs_expr: start_ex.to_string(),
                rhs_expr: end_ex.to_string(),
                proved: true,
                reason: "discovered_bound".to_string(),
                saturated: last_saturated,
                egraph_nodes: total_nodes,
                egraph_classes: total_classes,
                preorder_edges: total_edges,
                side_conditions: all_conds.into_iter().collect(),
                steps,
            });
        }
    }

    Ok(PreorderResponse {
        mode: "preorder".to_string(),
        lhs_expr: cfg.lhs_expr.to_string(),
        rhs_expr: cfg.lhs_expr.to_string(),
        proved: true,
        reason: "reflexive_only".to_string(),
        saturated: last_saturated,
        egraph_nodes: total_nodes,
        egraph_classes: total_classes,
        preorder_edges: total_edges,
        side_conditions: Vec::new(),
        steps: Vec::new(),
    })
}

#[allow(dead_code)]
fn _unused_symbol_anchor(_: Symbol) {}
