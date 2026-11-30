import Paper7.MainUniformTaylorInputs

/-! Coefficients of the actual shifted mismatch polynomial. At each
node the two relevant base-r digits are compared on the source file.
The resulting linear factors go to the ordinary truncated product. -/
noncomputable section
namespace Paper7.MainUniform.Taylor
open Scope NativeDfsControl NativeDfsControl.Files Numbers Polynomial MainLayout PhysicalChart
open scoped Polynomial BigOperators

theorem select {α:Type} (s:α→Word) (w:α→ℕ) (f:α→Bool) (a b:α→ℤ) (choice:Computes s (fun x=>[f x]))
    (left:Words.Out s w a) (right:Words.Out s w b):Words.Out s w (fun x=>if f x then a x else b x):=by
  apply (Loops.choose choice left right).congr;intro x;dsimp only;cases f x <;>rfl

theorem zero_ {α:Type} (s:α→Word) (w:α→ℕ) (width:N s w):Words.Out s w (fun _=>0):=
  Words.nat_word s w (fun _=>0) (fun _=>Nat.two_pow_pos _) width (const s 0)
theorem one_ {α:Type} (s:α→Word) (w:α→ℕ) (bits:∀i,0<w i) (width:N s w):Words.Out s w (fun _=>1):=
  Words.nat_word s w (fun _=>1) (fun i=>lt_of_lt_of_le (by decide:1<2^1) (Nat.pow_le_pow_right (by decide:0<2) (bits i))) width (const s 1)

def aa {Q:ℕ} (m:Fin Q→Bool) (t:ℕ) (h:Fin Q):ℤ:=if m h then ((h.val+1:ℕ):ℤ)-t else ((h.val+1:ℕ):ℤ)
def bb {Q:ℕ} (m:Fin Q→Bool) (h:Fin Q):ℤ:=if m h then -1 else 0
def neq_ {Q r:ℕ} (u y:Label (Fin Q) (Fin r)) (h:Fin Q):Bool:=decide ((y h).1≠(u h).2)
theorem factor_affine {Q r:ℕ} (u y:Label (Fin Q) (Fin r)) (t:ℕ) (h:Fin Q):
    (PhysicalChart.factor (t:ℤ) (mismatch u y) h).poly=C (aa (neq_ u y) t h)+C (bb (neq_ u y) h)*X:=by
  by_cases e:(y h).1=(u h).2
  · simp [PhysicalChart.factor,mismatch,neq_,aa,bb,e,HermiteEmitter.Expr.poly]
  · simp [PhysicalChart.factor,mismatch,neq_,aa,bb,e,HermiteEmitter.Expr.poly];ring

theorem mismatch_ {α:Type} (s:α→Word) (C:α→Scope.Input) (u y:(x:α)→Walk.L (C x).toSource)
    (h:(x:α)→Fin (C x).Q) (raw:Computes s (fun x=>(C x).file))
    (ux:N s (fun x=>((C x).code (u x)).val)) (yx:N s (fun x=>((C x).code (y x)).val)) (idx:N s (fun x=>(h x).val)):
    Computes s (fun x=>[neq_ (u x) (y x) (h x)]):=by
  have ur:=(Walk.words_ s C raw u ux).2
  have yl:=(Walk.words_ s C raw y yx).1
  have a:=Scope.Input.digit_ s C raw h (fun x=>Walk.left (C x).toSource (y x)) idx yl
  have b:=Scope.Input.digit_ s C raw h (fun x=>Walk.right (C x).toSource (u x)) idx ur
  apply (Loops.choose (equals a b) (constant s [false]).computes (constant s [true]).computes).congr
  intro x;dsimp only;simp only [decide_eq_true_eq,Fin.val_inj,Walk.left_digit,Walk.right_digit,neq_]
  by_cases e:(y x (h x)).1=(u x (h x)).2 <;>simp [e]

theorem beta_ {α:Type} (s:α→Word) (D:α→Scope.Input) (u y:(x:α)→Walk.L (D x).toSource)
    (w t j:α→ℕ) (raw:Computes s (fun x=>(D x).file)) (width:N s w) (node:N s t) (order:N s j)
    (ux:N s (fun x=>((D x).code (u x)).val)) (yx:N s (fun x=>((D x).code (y x)).val))
    (room:∀x,(D x).Q+1<2^w x) (bits:∀x,0<w x) (range_:∀x,t x≤(D x).Q):
    Words.Out s w (fun x=>(beta (t x:ℤ) (mismatch (u x) (y x))).poly.coeff (j x)):=by
  let q:=fun x=>(D x).Q
  let m:=fun x=>neq_ (u x) (y x)
  let r:=fun z:Σx,Fin (q x)=>pair (s z.1) (tally z.2.val)
  have data_:Computes r (s∘Sigma.fst):=(copy r).computes.first
  have at_:N r (fun z=>z.2.val):=(copy r).computes.second
  have wr:=data_.then_ (width.reindex Sigma.fst)
  have test:=mismatch_ r (D∘Sigma.fst) (fun z=>u z.1) (fun z=>y z.1) Sigma.snd
    (data_.then_ (raw.reindex Sigma.fst)) (data_.then_ (ux.reindex Sigma.fst)) (data_.then_ (yx.reindex Sigma.fst)) at_
  have h:=Words.nat_word r (w∘Sigma.fst) (fun z=>z.2.val+1) (fun z=>(Nat.succ_lt_succ z.2.isLt).trans (room z.1)) wr (plus at_ (const r 1))
  have shift:=Words.nat_word s w t (fun x=>(range_ x).trans_lt ((Nat.lt_succ_self _).trans (room x))) width node
  have a:=select r (w∘Sigma.fst) _ _ _ test
    (Words.arithmetic r (w∘Sigma.fst) _ _ .sub h (data_.then_ (shift.reindex Sigma.fst))) h
  have zero:=zero_ r (w∘Sigma.fst) wr
  have one:=one_ r (w∘Sigma.fst) (fun z=>bits z.1) wr
  have neg:=Words.arithmetic r (w∘Sigma.fst) _ _ .sub zero one
  have b:=select r (w∘Sigma.fst) _ _ _ test neg zero
  let end_:=fun x=>(⟨j x,Nat.lt_succ_self _⟩:Fin (j x+1))
  have number:=Scope.Input.arg s D raw 3
  have ans:=coefficient s w q (fun x=>j x+1) end_ (fun x=>aa (m x) (t x)) (fun x=>bb (m x))
    bits (fun x=>(D x).nodes) (fun _=>Nat.succ_pos _) width number (plus order (const s 1)) order a b
  have fact:=factorial s w q bits room width number
  have d:=select s w _ _ _ (equals order (const s 0)) fact (zero_ s w width)
  apply (Words.arithmetic s w _ _ .sub ans d).congr;intro x
  dsimp only [Words.operation,end_,m,decide_eq_true_eq]
  simp only [beta,HermiteEmitter.Expr.poly,HermiteEmitter.Expr.poly_product,factor_affine,factorial_poly,coeff_sub,coeff_C]
  by_cases e:j x=0 <;> simp [e,q]

end Paper7.MainUniform.Taylor
#print axioms Paper7.MainUniform.Taylor.mismatch_
#print axioms Paper7.MainUniform.Taylor.beta_
