import Paper7.NormalBarrierFreeReadout

/-! A two-party binary protocol starts on the original private inputs.
Every leaf carries its own actual J left/right factors. At every
branch the deciding party alone masks the corresponding subtable. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped Matrix BigOperators
open Filtered
variable {R I K:Type*} [CommRing R] {q b:ℕ}

inductive Talk (I K R:Type*) (q:ℕ) : ℕ→Type _
  | leaf {b} (left:I→Fin q→R) (right:Fin q→K→R) : Talk I K R q b
  | askLeft {b} (test:I→Bool) (yes no:Talk I K R q b) : Talk I K R q (b+1)
  | askRight {b} (test:K→Bool) (yes no:Talk I K R q b) : Talk I K R q (b+1)

def Talk.run : {b:ℕ}→Talk I K R q b→I→K→R
  | _,.leaf l r,i,k => ∑j,l i j*r j k
  | _,.askLeft test yes no,i,k => if test i then yes.run i k else no.run i k
  | _,.askRight test yes no,i,k => if test k then yes.run i k else no.run i k

theorem factor_add {w z:ℕ} {Y N:Matrix I K R} (y:Factors Y w) (n:Factors N z) :
    Factors (Y+N) (w+z) := by
  obtain ⟨u,v,h⟩ := y
  obtain ⟨s,t,j⟩ := n
  subst Y; subst N
  have size : Fintype.card (Fin w⊕Fin z)=w+z := by simp
  rw [←size]
  apply factors_terms (Z := Fin w⊕Fin z) (fun i => Sum.elim (u i) (s i)) (Sum.elim v t)
  intro i k
  simp [Fintype.sum_sum_type,Matrix.mul_apply]

theorem factor_mask {w:ℕ} {M:Matrix I K R} (f:Factors M w) (a:I→R) (b:K→R) :
    Factors (Matrix.of fun i k => a i*M i k*b k) w := by
  obtain ⟨u,v,h⟩ := f
  refine ⟨fun i j => a i*u i j,fun j k => v j k*b k,?_⟩
  ext i k
  simp only [h,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]

theorem Talk.factors (P:Talk I K R q b) :
    ∃w≤2^b*q,Factors (Matrix.of P.run) w := by
  induction P with
  | @leaf b l r =>
    refine ⟨q,by simpa using Nat.mul_le_mul_right q (Nat.one_le_two_pow (n := b)),l,r,?_⟩
    rfl
  | @askLeft b test yes no iy ino =>
    obtain ⟨w,hw,y⟩ := iy; obtain ⟨z,hz,n⟩ := ino
    let a (i:I) : R := if test i then 1 else 0
    let b' (i:I) : R := if test i then 0 else 1
    have factor := factor_add (factor_mask y a (fun _ => 1)) (factor_mask n b' (fun _ => 1))
    refine ⟨w+z,by rw [pow_succ]; nlinarith only [hw,hz],?_⟩
    convert factor using 1
    ext i k; cases eq:test i <;> simp [Talk.run,a,b',eq]
  | @askRight b test yes no iy ino =>
    obtain ⟨w,hw,y⟩ := iy; obtain ⟨z,hz,n⟩ := ino
    let a (k:K) : R := if test k then 1 else 0
    let b' (k:K) : R := if test k then 0 else 1
    have factor := factor_add (factor_mask y (fun _ => 1) a) (factor_mask n (fun _ => 1) b')
    refine ⟨w+z,by rw [pow_succ]; nlinarith only [hw,hz],?_⟩
    convert factor using 1
    ext i k; cases eq:test k <;> simp [Talk.run,a,b',eq]

theorem sum_protocols {T:Type*} [Fintype T] (P:T→Talk I K R q b) :
    ∃w≤Fintype.card T*2^b*q,Factors (Matrix.of fun i k => ∑t,(P t).run i k) w := by
  choose w size fact using fun t => (P t).factors
  choose l r eq using fact
  let Z := (t:T) × Fin (w t)
  have count : Fintype.card Z=∑t,w t := by simp [Z,Fintype.card_sigma]
  refine ⟨Fintype.card Z,?_,?_⟩
  · rw [count]
    calc
      _ ≤ ∑_t:T,2^b*q := Finset.sum_le_sum (fun t _ => size t)
      _ = _ := by simp [mul_assoc]
  · apply factors_terms (Z := Z) (fun i z => l z.1 i z.2) (fun z k => r z.1 z.2 k)
    intro i k
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun t _ => congrFun (congrFun (eq t) i) k)

theorem updates_lower {V:Type} [LinearOrder V] [Fintype V] {G:Paper7.DNNF.Graph V} {S:Finset V}
    (M:Crossing.Matching G S) (p g:ℕ) (hp:0<p) {T:Type*} [Fintype T]
    (P:T→Talk (Dim M.edges) (Dim M.edges) (ZMod (2^(p+g))) q b)
    (contributes:∀i k,graphTable M p g i k=∑t,(P t).run i k) :
    budget M.edges.card p≤Fintype.card T*2^b*q := by
  obtain ⟨w,bound,f⟩ := sum_protocols P
  have same : graphTable M p g=Matrix.of (fun i k => ∑t,(P t).run i k) := Matrix.ext contributes
  rw [←same] at f
  exact ((graph_least M p g hp).2 f).trans bound

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.updates_lower
