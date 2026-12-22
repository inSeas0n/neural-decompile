mod preorder;

use egg::{
    define_language, rewrite, BackoffScheduler, CostFunction, Extractor, FlatTerm, Id, Language,
    RecExpr, Rewrite, Runner, Symbol,
};
use serde::{Deserialize, Serialize};
use std::io::{self, Read};
use std::time::Duration;

define_language! {
    pub enum MathLang {
        Num(i64),
        "rat" = Rat([Id; 2]),
        "+" = Add([Id; 2]),
        "-" = Sub([Id; 2]),
        "*" = Mul([Id; 2]),
        "/" = Div([Id; 2]),
        "neg" = Neg(Id),
        "inv" = Inv(Id),
        "abs" = Abs(Id),
        "pow" = Pow([Id; 2]),
        "sq" = Sq(Id),
        "le" = Le([Id; 2]),
        "matmul" = MatMul([Id; 2]),
        "tr" = Tr(Id),
        "det" = Det(Id),
        "trans" = Trans(Id),
        "comm" = Comm([Id; 2]),
        "frob2" = Frob2(Id),
        Symbol(Symbol),
    }
}

pub(crate) struct MathCost;

impl CostFunction<MathLang> for MathCost {
    type Cost = usize;

    fn cost<C>(&mut self, enode: &MathLang, mut costs: C) -> Self::Cost
    where
        C: FnMut(Id) -> Self::Cost,
    {
        let op_cost: usize = match enode {
            MathLang::Num(_) | MathLang::Symbol(_) => 1,
            MathLang::Rat(_)
            | MathLang::Neg(_)
            | MathLang::Inv(_)
            | MathLang::Abs(_)
            | MathLang::Sq(_)
            | MathLang::Tr(_)
            | MathLang::Det(_)
            | MathLang::Trans(_)
            | MathLang::Comm(_)
            | MathLang::Frob2(_) => 2,
            MathLang::Add(_)
            | MathLang::Sub(_)
            | MathLang::Mul(_)
            | MathLang::Le(_)
            | MathLang::MatMul(_) => 3,
            MathLang::Pow(_) => 3,
            MathLang::Div(_) => 4,
        };
        enode.fold(op_cost, |sum, id| sum.saturating_add(costs(id)))
    }
}

fn ring_rules() -> Vec<Rewrite<MathLang, ()>> {
    let mut rules: Vec<Rewrite<MathLang, ()>> = vec![
        // Fast one-way identity/annihilator rules (both sides, fire in iteration 1)
        rewrite!("add-zero"; "(+ ?a 0)" => "?a"),
        rewrite!("zero-add"; "(+ 0 ?a)" => "?a"),
        rewrite!("sub-zero"; "(- ?a 0)" => "?a"),
        rewrite!("zero-sub"; "(- 0 ?a)" => "(neg ?a)"),
        rewrite!("sub-self"; "(- ?a ?a)" => "0"),
        rewrite!("mul-zero"; "(* ?a 0)" => "0"),
        rewrite!("zero-mul"; "(* 0 ?a)" => "0"),
        rewrite!("mul-one"; "(* ?a 1)" => "?a"),
        rewrite!("one-mul"; "(* 1 ?a)" => "?a"),
        rewrite!("div-one"; "(/ ?a 1)" => "?a"),
        rewrite!("neg-zero"; "(neg 0)" => "0"),
        rewrite!("neg-neg"; "(neg (neg ?a))" => "?a"),
        rewrite!("add-neg-self"; "(+ ?a (neg ?a))" => "0"),
        rewrite!("pow-one"; "(pow ?a 1)" => "?a"),
        rewrite!("pow-zero"; "(pow ?a 0)" => "1"),
        rewrite!("rat-one"; "(rat ?a 1)" => "?a"),
        rewrite!("rat-zero"; "(rat 0 ?b)" => "0"),
        rewrite!("sq-neg"; "(sq (neg ?a))" => "(sq ?a)"),
        rewrite!("abs-neg"; "(abs (neg ?a))" => "(abs ?a)"),
        rewrite!("abs-abs"; "(abs (abs ?a))" => "(abs ?a)"),
        rewrite!("abs-sq"; "(sq (abs ?a))" => "(sq ?a)"),
        // Commutativity
        rewrite!("add-comm"; "(+ ?a ?b)" => "(+ ?b ?a)"),
        rewrite!("mul-comm"; "(* ?a ?b)" => "(* ?b ?a)"),
        // Contracting algebraic identities (directed toward lower-cost canonical forms)
        rewrite!("double-add"; "(+ ?a ?a)" => "(* 2 ?a)"),
        rewrite!("factor-l"; "(+ (* ?a ?b) (* ?a ?c))" => "(* ?a (+ ?b ?c))"),
        rewrite!("factor-sub"; "(- (* ?a ?b) (* ?a ?c))" => "(* ?a (- ?b ?c))"),
        rewrite!("sq-add-rev"; "(+ (+ (sq ?a) (* 2 (* ?a ?b))) (sq ?b))" => "(sq (+ ?a ?b))"),
        rewrite!("sq-sub-rev"; "(+ (- (sq ?a) (* 2 (* ?a ?b))) (sq ?b))" => "(sq (- ?a ?b))"),
        rewrite!("sq-sub-sq"; "(- (sq ?a) (sq ?b))" => "(* (- ?a ?b) (+ ?a ?b))"),
        rewrite!("sq-def-rev"; "(* ?a ?a)" => "(sq ?a)"),
        rewrite!("pow-two-sq"; "(pow ?a 2)" => "(sq ?a)"),
    ];
    rules.extend(rewrite!("add-assoc"; "(+ (+ ?a ?b) ?c)" <=> "(+ ?a (+ ?b ?c))"));
    rules.extend(rewrite!("mul-assoc"; "(* (* ?a ?b) ?c)" <=> "(* ?a (* ?b ?c))"));
    rules.extend(rewrite!("sub-to-add-neg"; "(- ?a ?b)" <=> "(+ ?a (neg ?b))"));
    rules.extend(rewrite!("inv-to-div"; "(inv ?a)" <=> "(/ 1 ?a)"));
    rules.extend(rewrite!("one-div-mul"; "(* (/ 1 ?e) ?x)" <=> "(/ ?x ?e)"));
    rules
}

fn matrix_trace_rules() -> Vec<Rewrite<MathLang, ()>> {
    let mut rules: Vec<Rewrite<MathLang, ()>> = vec![
        rewrite!("tr-mul-comm"; "(tr (matmul ?a ?b))" => "(tr (matmul ?b ?a))"),
        rewrite!("tr-transpose"; "(tr (trans ?a))" => "(tr ?a)"),
        rewrite!("trans-trans"; "(trans (trans ?a))" => "?a"),
        rewrite!("det-transpose"; "(det (trans ?a))" => "(det ?a)"),
        rewrite!("frob2-def-rev"; "(tr (matmul (trans ?a) ?a))" => "(frob2 ?a)"),
        rewrite!("comm-def-rev"; "(- (matmul ?a ?b) (matmul ?b ?a))" => "(comm ?a ?b)"),
    ];
    rules.extend(
        rewrite!("matmul-assoc"; "(matmul (matmul ?a ?b) ?c)" <=> "(matmul ?a (matmul ?b ?c))"),
    );
    rules.extend(rewrite!("tr-add"; "(tr (+ ?a ?b))" <=> "(+ (tr ?a) (tr ?b))"));
    rules.extend(rewrite!("tr-sub"; "(tr (- ?a ?b))" <=> "(- (tr ?a) (tr ?b))"));
    rules.extend(rewrite!("tr-scale"; "(tr (* ?c ?a))" <=> "(* ?c (tr ?a))"));
    rules.extend(
        rewrite!("trans-matmul"; "(trans (matmul ?a ?b))" <=> "(matmul (trans ?b) (trans ?a))"),
    );
    rules.extend(rewrite!("det-mul"; "(det (matmul ?a ?b))" <=> "(* (det ?a) (det ?b))"));
    rules
}

#[derive(Deserialize)]
struct Request {
    #[serde(default = "default_mode")]
    mode: String,
    expr: String,
    #[serde(default)]
    target_expr: Option<String>,
    #[serde(default = "default_direction")]
    direction: String,
    #[serde(default)]
    nonneg_vars: Vec<String>,
    #[serde(default)]
    pos_vars: Vec<String>,
    #[serde(default)]
    assumptions: Vec<String>,
    #[serde(default = "default_preorder_rounds")]
    preorder_rounds: usize,
    #[serde(default = "default_node_limit")]
    node_limit: usize,
    #[serde(default = "default_iter_limit")]
    iter_limit: usize,
    #[serde(default = "default_time_limit")]
    time_limit_secs: f64,
    #[serde(default = "default_rulesets")]
    rules: Vec<String>,
}

fn default_mode() -> String {
    "simplify".to_string()
}
fn default_direction() -> String {
    "upper".to_string()
}
fn default_preorder_rounds() -> usize {
    3
}
fn default_node_limit() -> usize {
    2_000
}
fn default_iter_limit() -> usize {
    12
}
fn default_time_limit() -> f64 {
    2.0
}
fn default_rulesets() -> Vec<String> {
    vec!["ring".to_string(), "matrix_trace".to_string()]
}

#[derive(Serialize)]
struct RewriteStep {
    rule: String,
    direction: String,
    term: String,
}

#[derive(Serialize)]
struct Response {
    input_expr: String,
    best_expr: String,
    input_cost: usize,
    best_cost: usize,
    saturated: bool,
    egraph_nodes: usize,
    egraph_classes: usize,
    steps: Vec<RewriteStep>,
    flat_explanation: String,
}

pub(crate) fn find_rule_in_flat(ft: &FlatTerm<MathLang>) -> Option<(String, String)> {
    if let Some(r) = ft.forward_rule {
        return Some((r.to_string(), "fwd".to_string()));
    }
    if let Some(r) = ft.backward_rule {
        return Some((r.to_string(), "rev".to_string()));
    }
    for ch in &ft.children {
        if let Some(found) = find_rule_in_flat(ch) {
            return Some(found);
        }
    }
    None
}

pub(crate) fn render_plain_flat(ft: &FlatTerm<MathLang>) -> String {
    if ft.children.is_empty() {
        format!("{}", ft.node)
    } else {
        let parts: Vec<String> = ft.children.iter().map(render_plain_flat).collect();
        format!("({} {})", ft.node, parts.join(" "))
    }
}

pub(crate) fn compute_expr_cost(expr: &RecExpr<MathLang>) -> usize {
    let nodes = expr.as_ref();
    let mut memo = vec![0usize; nodes.len()];
    for (idx, node) in nodes.iter().enumerate() {
        let mut cf = MathCost;
        memo[idx] = cf.cost(node, |id| memo[usize::from(id)]);
    }
    *memo.last().unwrap_or(&0)
}

fn collect_rules(rulesets: &[String]) -> Result<Vec<Rewrite<MathLang, ()>>, String> {
    let mut rules: Vec<Rewrite<MathLang, ()>> = Vec::new();
    for rs in rulesets {
        match rs.as_str() {
            "ring" => rules.extend(ring_rules()),
            "matrix_trace" => rules.extend(matrix_trace_rules()),
            "preorder" => {
                // Preorder rules are applied by preorder::run_preorder_saturation;
                // accept "preorder" in rulesets cleanly.
            }
            other => return Err(format!("unknown ruleset: {}", other)),
        }
    }
    if rules.is_empty() {
        rules.extend(ring_rules());
    }
    Ok(rules)
}

fn main() {
    let mut buf = String::new();
    if let Err(e) = io::stdin().read_to_string(&mut buf) {
        eprintln!("stdin read error: {}", e);
        std::process::exit(2);
    }
    let req: Request = match serde_json::from_str(&buf) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("json parse error: {}", e);
            std::process::exit(2);
        }
    };
    let start_expr: RecExpr<MathLang> = match req.expr.parse() {
        Ok(e) => e,
        Err(e) => {
            eprintln!("sexpr parse error: {}", e);
            std::process::exit(2);
        }
    };

    let rules = match collect_rules(&req.rules) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{}", e);
            std::process::exit(2);
        }
    };

    if req.mode == "preorder" {
        let target_parsed: Option<RecExpr<MathLang>> = match &req.target_expr {
            Some(t) => match t.parse() {
                Ok(ex) => Some(ex),
                Err(e) => {
                    eprintln!("target sexpr parse error: {}", e);
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let cfg = preorder::PreorderConfig {
            lhs_expr: &start_expr,
            target_expr: target_parsed.as_ref(),
            direction: &req.direction,
            nonneg_vars: &req.nonneg_vars,
            pos_vars: &req.pos_vars,
            assumptions: &req.assumptions,
            eq_rules: &rules,
            node_limit: req.node_limit,
            iter_limit: req.iter_limit,
            time_limit_secs: req.time_limit_secs,
            preorder_rounds: req.preorder_rounds,
        };
        match preorder::run_preorder_saturation(cfg) {
            Ok(resp) => match serde_json::to_string(&resp) {
                Ok(s) => println!("{}", s),
                Err(e) => {
                    eprintln!("json serialize error: {}", e);
                    std::process::exit(2);
                }
            },
            Err(e) => {
                eprintln!("preorder error: {}", e);
                std::process::exit(2);
            }
        }
        return;
    }

    if req.mode != "simplify" {
        eprintln!("unknown mode: {}", req.mode);
        std::process::exit(2);
    }

    // Proof-producing e-graph safety cap prevents exponential explanation forest blowup
    let node_limit = req.node_limit.min(5_000);
    let iter_limit = req.iter_limit.min(20);
    let scheduler = BackoffScheduler::default()
        .with_initial_match_limit(64)
        .with_ban_length(5);
    let mut runner = Runner::default()
        .with_explanations_enabled()
        .with_explanation_length_optimization()
        .with_node_limit(node_limit)
        .with_iter_limit(iter_limit)
        .with_time_limit(Duration::from_secs_f64(req.time_limit_secs.clamp(0.05, 10.0)))
        .with_scheduler(scheduler)
        .with_expr(&start_expr)
        .run(&rules);

    let root = runner.roots[0];
    let extractor = Extractor::new(&runner.egraph, MathCost);
    let (best_cost, best_expr) = extractor.find_best(root);
    let input_cost = compute_expr_cost(&start_expr);
    let saturated = matches!(runner.stop_reason, Some(egg::StopReason::Saturated));
    let egraph_nodes = runner.egraph.total_size();
    let egraph_classes = runner.egraph.number_of_classes();

    let mut explanation = runner.explain_equivalence(&start_expr, &best_expr);
    let flat_explanation = explanation.get_flat_string();
    let flat_terms = explanation.make_flat_explanation();

    let mut steps: Vec<RewriteStep> = Vec::new();
    for ft in flat_terms.iter().skip(1) {
        let (rule, direction) =
            find_rule_in_flat(ft).unwrap_or_else(|| ("congruence".to_string(), "fwd".to_string()));
        steps.push(RewriteStep {
            rule,
            direction,
            term: render_plain_flat(ft),
        });
    }

    let resp = Response {
        input_expr: start_expr.to_string(),
        best_expr: best_expr.to_string(),
        input_cost,
        best_cost,
        saturated,
        egraph_nodes,
        egraph_classes,
        steps,
        flat_explanation,
    };

    match serde_json::to_string(&resp) {
        Ok(s) => println!("{}", s),
        Err(e) => {
            eprintln!("json serialize error: {}", e);
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::preorder::{run_preorder_saturation, PreorderConfig};

    fn run_preorder_goal(
        lhs: &str,
        rhs: &str,
        nonneg_vars: &[&str],
        pos_vars: &[&str],
        assumptions: &[&str],
    ) -> preorder::PreorderResponse {
        let lhs_ex: RecExpr<MathLang> = lhs.parse().unwrap();
        let rhs_ex: RecExpr<MathLang> = rhs.parse().unwrap();
        let nn: Vec<String> = nonneg_vars.iter().map(|s| s.to_string()).collect();
        let pv: Vec<String> = pos_vars.iter().map(|s| s.to_string()).collect();
        let asms: Vec<String> = assumptions.iter().map(|s| s.to_string()).collect();
        let eq = ring_rules();
        let cfg = PreorderConfig {
            lhs_expr: &lhs_ex,
            target_expr: Some(&rhs_ex),
            direction: "upper",
            nonneg_vars: &nn,
            pos_vars: &pv,
            assumptions: &asms,
            eq_rules: &eq,
            node_limit: 2_500,
            iter_limit: 8,
            time_limit_secs: 3.0,
            preorder_rounds: 3,
        };
        run_preorder_saturation(cfg).unwrap()
    }

    #[test]
    fn test_sq_nonneg_and_sum() {
        let r1 = run_preorder_goal("0", "(sq x)", &[], &[], &[]);
        assert!(r1.proved, "0 <= x^2 should prove");
        assert!(r1.steps.iter().any(|s| s.rule == "sq-nonneg"));

        let r2 = run_preorder_goal("0", "(+ (sq x) (sq y))", &[], &[], &[]);
        assert!(r2.proved, "0 <= x^2 + y^2 should prove");
    }

    #[test]
    fn test_young_and_weighted_young() {
        let r = run_preorder_goal("(* 2 (* a b))", "(+ (sq a) (sq b))", &[], &[], &[]);
        assert!(r.proved, "2ab <= a^2 + b^2 should prove");
        assert!(r.steps.iter().any(|s| s.rule == "young-2ab"));

        let rw = run_preorder_goal(
            "(* 2 (* a b))",
            "(+ (* eps (sq a)) (* (/ 1 eps) (sq b)))",
            &[],
            &["eps"],
            &[],
        );
        assert!(rw.proved, "weighted Young with eps > 0 should prove");
        assert!(rw.steps.iter().any(|s| s.rule == "weighted-young"));

        // Negative control: missing eps > 0 must NOT prove weighted Young
        let rw_bad = run_preorder_goal(
            "(* 2 (* a b))",
            "(+ (* eps (sq a)) (* (/ 1 eps) (sq b)))",
            &[],
            &[],
            &[],
        );
        assert!(!rw_bad.proved, "weighted Young without eps > 0 must fail");
    }

    #[test]
    fn test_negative_reversed_young_rejected() {
        let r = run_preorder_goal("(+ (sq a) (sq b))", "(* 2 (* a b))", &[], &[], &[]);
        assert!(!r.proved, "reversed Young a^2 + b^2 <= 2ab must be rejected");
    }

    #[test]
    fn test_nonneg_scaling_and_negative_missing_guard() {
        let ok = run_preorder_goal(
            "(* c (* 2 (* a b)))",
            "(* c (+ (sq a) (sq b)))",
            &["c"],
            &[],
            &[],
        );
        assert!(ok.proved, "c >= 0 => c*(2ab) <= c*(a^2 + b^2) should prove");

        let bad = run_preorder_goal(
            "(* c (* 2 (* a b)))",
            "(* c (+ (sq a) (sq b)))",
            &[],
            &[],
            &[],
        );
        assert!(
            !bad.proved,
            "unrestricted c => c*(2ab) <= c*(a^2 + b^2) must be rejected"
        );
    }

    #[test]
    fn test_cauchy_schwarz_2d_and_3d() {
        let cs2 = run_preorder_goal(
            "(sq (+ (* a c) (* b d)))",
            "(* (+ (sq a) (sq b)) (+ (sq c) (sq d)))",
            &[],
            &[],
            &[],
        );
        assert!(cs2.proved, "2D Cauchy-Schwarz should prove");

        let cs3 = run_preorder_goal(
            "(sq (+ (+ (* a d) (* b e)) (* c f)))",
            "(* (+ (+ (sq a) (sq b)) (sq c)) (+ (+ (sq d) (sq e)) (sq f)))",
            &[],
            &[],
            &[],
        );
        assert!(cs3.proved, "3D Cauchy-Schwarz should prove");
    }

    #[test]
    fn test_schur_2x2_lower_and_psd() {
        let lower = run_preorder_goal(
            "(* (- c (/ (sq b) a)) (sq y))",
            "(+ (+ (* a (sq x)) (* 2 (* b (* x y)))) (* c (sq y)))",
            &[],
            &["a"],
            &[],
        );
        assert!(lower.proved, "Schur 2x2 lower bound with a > 0 should prove");

        let psd = run_preorder_goal(
            "0",
            "(+ (+ (* a (sq x)) (* 2 (* b (* x y)))) (* c (sq y)))",
            &[],
            &["a"],
            &["(le (sq b) (* a c))"],
        );
        assert!(psd.proved, "Schur 2x2 PSD with a > 0 and b^2 <= a*c should prove");

        // Negative: without b^2 <= a*c, 0 <= quad must fail
        let psd_bad = run_preorder_goal(
            "0",
            "(+ (+ (* a (sq x)) (* 2 (* b (* x y)))) (* c (sq y)))",
            &[],
            &["a"],
            &[],
        );
        assert!(!psd_bad.proved, "Schur 2x2 PSD without det >= 0 must fail");
    }

    #[test]
    fn test_abs_triangle_chained_and_add_mono() {
        let tri = run_preorder_goal(
            "(abs (+ (+ a b) c))",
            "(+ (+ (abs a) (abs b)) (abs c))",
            &[],
            &[],
            &[],
        );
        assert!(tri.proved, "3-term triangle inequality should prove");

        let mono = run_preorder_goal(
            "(+ x y)",
            "(+ u v)",
            &[],
            &[],
            &["(le x u)", "(le y v)"],
        );
        assert!(mono.proved, "x <= u and y <= v => x + y <= u + v should prove");
    }

    #[test]
    fn test_composite_antimono_div_amgm3_and_strict_pos_guards() {
        let comp = run_preorder_goal(
            "(+ (* c (* 2 (* a b))) d)",
            "(+ (* c (+ (sq a) (sq b))) d)",
            &["c"],
            &[],
            &[],
        );
        assert!(comp.proved, "c*(2ab) + d <= c*(a^2+b^2) + d with c >= 0 should prove");

        let neg_anti = run_preorder_goal(
            "(neg (+ (sq a) (sq b)))",
            "(neg (* 2 (* a b)))",
            &[],
            &[],
            &[],
        );
        assert!(neg_anti.proved, "-(a^2+b^2) <= -(2ab) via neg-antimono should prove");

        let div_ok = run_preorder_goal(
            "(/ (* 2 (* a b)) p)",
            "(/ (+ (sq a) (sq b)) p)",
            &[],
            &["p"],
            &[],
        );
        assert!(div_ok.proved, "2ab/p <= (a^2+b^2)/p with p > 0 should prove");

        let div_bad = run_preorder_goal(
            "(/ (* 2 (* a b)) p)",
            "(/ (+ (sq a) (sq b)) p)",
            &["p"],
            &[],
            &[],
        );
        assert!(!div_bad.proved, "division by p >= 0 (not strictly positive) must fail");

        let wy_nonneg_only = run_preorder_goal(
            "(* 2 (* a b))",
            "(+ (* eps (sq a)) (* (/ 1 eps) (sq b)))",
            &["eps"],
            &[],
            &[],
        );
        assert!(
            !wy_nonneg_only.proved,
            "weighted Young with eps >= 0 (not strictly positive) must fail"
        );

        let schur_nonneg_only = run_preorder_goal(
            "(* (- c (/ (sq b) a)) (sq y))",
            "(+ (+ (* a (sq x)) (* 2 (* b (* x y)))) (* c (sq y)))",
            &["a"],
            &[],
            &[],
        );
        assert!(
            !schur_nonneg_only.proved,
            "Schur lower bound with a >= 0 (not strictly positive) must fail"
        );

        let amgm3 = run_preorder_goal(
            "(+ (+ (* a b) (* b c)) (* c a))",
            "(+ (+ (sq a) (sq b)) (sq c))",
            &[],
            &[],
            &[],
        );
        assert!(amgm3.proved, "ab + bc + ca <= a^2 + b^2 + c^2 should prove");

        let sub_anti = run_preorder_goal(
            "(- z (+ (sq a) (sq b)))",
            "(- z (* 2 (* a b)))",
            &[],
            &[],
            &[],
        );
        assert!(sub_anti.proved, "z - (a^2+b^2) <= z - 2ab should prove");
    }
}
