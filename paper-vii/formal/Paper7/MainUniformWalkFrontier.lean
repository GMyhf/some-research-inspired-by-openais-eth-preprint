import Paper7.MainUniformWalkIndices
import Paper7.FinitePrecisionWalkEmitter

/-! One ordinary-file pass of the integer replacement walk. Both
columns are complete arrays in physical label order. Every neighbour
address is recovered from the raw two label words and the site. -/
noncomputable section
namespace Paper7.MainUniform.Walk
open Scope NativeDfsControl NativeDfsControl.Files Numbers MainLayout
open scoped BigOperators

theorem size_ {α:Type} (s:α→Word) (C:α→Scope.Input) (raw:Computes s (fun x=>(C x).file)):
    N s (fun x=>(C x).Size):=let w:=Scope.Input.words_ s C raw;mul w w

theorem parity (j:ℕ) (a:ℤ):(if j%2=0 then a else -a)=(-1:ℤ)^j*a:=by
  by_cases h:Even j
  · rw [if_pos (Nat.even_iff.mp h),h.neg_one_pow,one_mul]
  · rw [if_neg (fun e=>h (Nat.even_iff.mpr e)),(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_one_mul]

theorem signed {α:Type} (s:α→Word) (w n:α→ℕ) (a:α→ℤ) (width:N s w) (num:N s n)
    (value:Words.Out s w a):Words.Out s w (fun x=>(-1:ℤ)^(n x)*a x):=by
  have z:=Words.nat_word s w (fun _=>0) (fun x=>Nat.two_pow_pos _) width (const s 0)
  have minus_:=Words.arithmetic s w _ _ .sub z value
  have flag:=equals (rem_ num (const s 2) (fun _=>by decide)) (const s 0)
  apply (Loops.choose flag value minus_).congr;intro x
  dsimp only;simp only [decide_eq_true_eq,Words.operation,Int.natCast_zero,zero_sub]
  split_ifs with h <;>rw [←parity] <;>simp only [h,if_true,if_false]

abbrev vector (c:Scope.Input) (w:ℕ) (f:Fin c.Size→ℤ):Word:=Words.bank w c.Size (Words.expansion f)
def column (c:Scope.Input) (lo j:ℕ) (y:Fin c.Size) (a:Fin c.Size):ℤ:=chain lo j (c.code.symm a) (c.code.symm y)
def summed (c:Scope.Input) (lo j:ℕ) (y:Fin c.Size) (a:Fin c.Size):ℤ:=WalkEmitter.weight j (fun h=>column c lo h y a)

section
variable {α:Type} (s:α→Word) (C:α→Scope.Input) (w lo j:α→ℕ) (y:(x:α)→Fin (C x).Size)
variable (raw:Computes s (fun x=>(C x).file)) (width:N s w) (base_:N s lo) (stage:N s j)
variable (positive:∀x,0<w x) (room:∀x,lo x+j x+1<2^w x)
variable (front:Computes s (fun x=>vector (C x) (w x) (column (C x) (lo x) (j x) (y x))))
include raw width base_ stage positive room front

theorem advance:
    Computes s (fun x=>vector (C x) (w x) (column (C x) (lo x) (j x+1) (y x))):=by
  let n:=fun x=>(C x).Size
  let row:=fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)
  let old:=fun x=>column (C x) (lo x) (j x) (y x)
  let key:=fun p:Σx,Fin (n x)=>(C p.1).code.symm p.2
  have pr:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have ix:N row (fun p=>p.2.val):=(copy row).computes.second
  have wrow:=pr.then_ (width.reindex Sigma.fst)
  have oldrow:=pr.then_ (front.reindex Sigma.fst)
  have rawrow:=pr.then_ (raw.reindex Sigma.fst)
  have v:=Words.read row (w∘Sigma.fst) (n∘Sigma.fst) (fun p=>old p.1) Sigma.snd wrow ix oldrow
  let site:=fun z:Σp:Σx,Fin (n x),Fin (C p.1).Q=>pair (row z.1) (tally z.2.val)
  have rr:Computes site (row∘Sigma.fst):=(copy site).computes.first
  have tm:N site (fun z=>z.2.val):=(copy site).computes.second
  have rsite:=rr.then_ (rawrow.reindex Sigma.fst)
  have wsite:=rr.then_ (wrow.reindex Sigma.fst)
  have ksite:N site (fun z=>((C z.1.1).code (key z.1)).val):=
    (rr.then_ (ix.reindex Sigma.fst)).congr (fun z=>by simp only [key,Equiv.apply_symm_apply,Function.comp_apply])
  have adr:=neighbor site (fun z=>C z.1.1) rsite (fun z=>key z.1) Sigma.snd ksite tm
  let nei:=fun z:Σp:Σx,Fin (n x),Fin (C p.1).Q=>(C z.1.1).code (exchange z.2 (key z.1))
  have nv:=Words.read site (fun z=>w z.1.1) (fun z=>n z.1.1) (fun z=>old z.1.1) nei wsite adr
    (rr.then_ (oldrow.reindex Sigma.fst))
  let d:=fun (p:Σx,Fin (n x)) (t:Fin (C p.1).Q)=>old p.1 p.2-old p.1 ((C p.1).code (exchange t (key p)))
  have dif:=Words.arithmetic site (fun z=>w z.1.1) _ _ .sub (rr.then_ (v.reindex Sigma.fst)) nv
  have sum:=Words.Fold.apply_ row (w∘Sigma.fst) (fun p=>(C p.1).Q) d false (fun p=>positive p.1)
    (fun p=>(C p.1).nodes) wrow (Scope.Input.arg row (C∘Sigma.fst) rawrow 3) dif
  have a:=Words.nat_word s w (fun x=>lo x+j x) (fun x=>(Nat.lt_succ_self _).trans (room x)) width (plus base_ stage)
  have doubled:=Words.arithmetic s w _ _ .add a a
  have prod:=Words.arithmetic row (w∘Sigma.fst) _ _ .mul (pr.then_ (doubled.reindex Sigma.fst)) v
  have ans:=Words.arithmetic row (w∘Sigma.fst) _ _ .sub sum prod
  apply Words.write s w n _ (fun x=>Nat.mul_pos (C x).db.positive (C x).db.positive) (size_ s C raw)
  apply ans.congr;intro p
  dsimp only [Words.operation,Function.comp_apply,Bool.false_eq_true,if_false]
  congr 2
  change (∑t,d p t)-_ =increment (lo p.1+j p.1) _ (key p) _
  simp only [increment,d,old,column,key,Equiv.symm_apply_apply,Nat.cast_add]
  ring

omit base_ room front positive in
theorem mix (small:∀x,j x+1<2^w x)
    (prev:Computes s (fun x=>vector (C x) (w x) (summed (C x) (lo x) (j x) (y x))))
    (next:Computes s (fun x=>vector (C x) (w x) (column (C x) (lo x) (j x+1) (y x)))):
    Computes s (fun x=>vector (C x) (w x) (summed (C x) (lo x) (j x+1) (y x))):=by
  let n:=fun x=>(C x).Size
  let row:=fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)
  have pr:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have ix:N row (fun p=>p.2.val):=(copy row).computes.second
  have wrow:=pr.then_ (width.reindex Sigma.fst)
  have val_:=Words.read row (w∘Sigma.fst) (n∘Sigma.fst) (fun p=>summed (C p.1) (lo p.1) (j p.1) (y p.1))
    Sigma.snd wrow ix (pr.then_ (prev.reindex Sigma.fst))
  have delta:=Words.read row (w∘Sigma.fst) (n∘Sigma.fst) (fun p=>column (C p.1) (lo p.1) (j p.1+1) (y p.1))
    Sigma.snd wrow ix (pr.then_ (next.reindex Sigma.fst))
  have suc:=plus stage (const s 1)
  have factor:=Words.nat_word s w (fun x=>j x+1) small width suc
  have a:=Words.arithmetic row (w∘Sigma.fst) _ _ .mul (pr.then_ (factor.reindex Sigma.fst)) val_
  have b:=signed row (w∘Sigma.fst) (fun p=>j p.1+1) _ wrow (pr.then_ (suc.reindex Sigma.fst)) delta
  have add:=Words.arithmetic row (w∘Sigma.fst) _ _ .add a b
  apply Words.write s w n _ (fun x=>Nat.mul_pos (C x).db.positive (C x).db.positive) (size_ s C raw)
  apply add.congr;intro p
  dsimp only [Words.operation,Function.comp_apply,summed]
  rw [WalkEmitter.weight_succ]

end
end Paper7.MainUniform.Walk
#print axioms Paper7.MainUniform.Walk.advance
#print axioms Paper7.MainUniform.Walk.mix
