import Paper7.AlgebraPermissionSparseSchedule
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Common scalar receiver features at the actual sender rows. A single
scalar with sparse, negative or widely spaced values needs at most 2p
features per final cell. Legality is tested only on its attained rows. -/
namespace Paper7.SparseScalar
open Finset Polynomial SparseRadix SparseAtlas SparseSchedule FinitePrecision
open TruncatedProbeMenu (Base reduce)
variable {R D S I X Y:Type} [CommRing R] [IsDomain R] [Fintype D] [Nonempty D] {π:R}
variable (sys:Digits π D) (A:Atlas R S)
abbrev Key (n:ℕ):=A.Cells×Fin n
noncomputable def left (n:ℕ) (s:S) (m:Key A n):R:=if A.loc s=m.1 then A.param s^m.2.val else 0

include sys in
theorem features {p:ℕ} (hp:0<p) (f:S→R) (local_:f∈localAlgebra A π p):
    ∃c:Key A (Fintype.card D*p)→R,∀s,π^p∣f s-∑m,left A _ s m*c m:=by
  classical
  choose H hH using local_
  let T (w:A.Cells):=SparseDegree.truncate sys p (H w)
  let n:=Fintype.card D*p
  refine ⟨fun m=>(T m.1).coeff m.2.val,?_⟩
  intro s
  have eq_:∑m:Key A n,left A n s m*(T m.1).coeff m.2.val=(T (A.loc s)).eval (A.param s):=by
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single (A.loc s) (fun i _ ne=>by simp [left,Ne.symm ne]) (by simp)]
    simp only [left,if_true]
    rw [eval_eq_sum_range' (SparseDegree.low sys p hp _),←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _=>mul_comm _ _)
  rw [eq_]
  have hb:=dvd_add (hH (A.loc s) s rfl) (SparseDegree.congruent sys p (H (A.loc s)) (A.param s))
  convert hb using 1;ring

variable [Fintype S] [Nonempty S] [DecidableEq S]
variable {p:ℕ} {raw:I→S→ℤ} {L:List ℕ}
theorem word_features (z:S→Base) (inputs:∀i,∃P:Base[X],∀s,(raw i s:Base)=P.eval (z s)) (hp:0<p):
    ∃A:Atlas Base S,Fintype.card A.Cells≤bound 2 (p+L.sum) L ∧
      ∀f:S→Word p,PromisePrecision.Program raw L p f→
        ∃c:Key A (2*p)→Word p,∀s,f s=∑m,reduce p (left A _ s m)*c m:=by
  obtain ⟨G,small,law⟩:=dyadic_atlas z raw inputs L p hp
  refine ⟨G,small,?_⟩
  intro f hf
  obtain ⟨v,hv,ev⟩:=PromisePrecision.program_sound hf
  have result:∃c:Key G (2*p)→Base,∀s,(2:Base)^p∣v s-∑m,left G _ s m*c m:=by
    simpa only [Fintype.card_fin] using features SparseRadix.binary G hp v (law hv)
  obtain ⟨c,hc⟩:=result
  refine ⟨fun m=>reduce p (c m),?_⟩
  intro s
  have h:=(PromisePrecision.reduce_zero_iff p _).mpr (hc s)
  rw [map_sub,sub_eq_zero,ev,map_sum] at h
  simpa only [map_mul] using h

theorem matrix [Fintype X] [Fintype Y] (msg:X→S) (z:S→Base)
    (inputs:∀i,∃P:Base[X],∀s,(raw i s:Base)=P.eval (z s)) (hp:0<p)
    (F:S→Y→Word p) (programs:∀y,PromisePrecision.Program raw L p (fun s=>F s y)):
    ∃K:Matrix X Y ℤ,(∀x y,(K x y:Word p)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>(K x y:ℚ))≤2*p*bound 2 (p+L.sum) L:=by
  obtain ⟨G,small,all_⟩:=word_features (L:=L) z inputs hp
  choose c hc using fun y=>all_ _ (programs y)
  let U (x:X) (m:Key G (2*p)):ℤ:=(reduce p (left G _ (msg x) m)).val
  let V (m:Key G (2*p)) (y:Y):ℤ:=(c y m).val
  let K:Matrix X Y ℤ:=fun x y=>∑m,U x m*V m y
  refine ⟨K,?_,?_⟩
  · intro x y
    simp only [K,U,V,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact (hc y (msg x)).symm
  · let A:Matrix X (Key G (2*p)) ℚ:=fun x m=>U x m
    let B:Matrix (Key G (2*p)) Y ℚ:=fun m y=>V m y
    have product:(fun (x:X) (y:Y)=>(K x y:ℚ))=A*B:=by ext x y;simp [K,A,B,Matrix.mul_apply]
    rw [product]
    apply ((Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)).trans
    simpa [Key,mul_comm] using Nat.mul_le_mul_left (2*p) small

theorem integer [Fintype X] [Fintype Y] (msg:X→S) (z:S→ℤ) (hp:0<p)
    (F:S→Y→Word p) (programs:∀y,PromisePrecision.Program (fun _:Unit=>z) L p (fun s=>F s y)):
    ∃K:Matrix X Y ℤ,(∀x y,(K x y:Word p)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>(K x y:ℚ))≤2*p*bound 2 (p+L.sum) L:=by
  exact matrix msg (fun s=>(z s:Base)) (fun _=>⟨Polynomial.X,by simp⟩) hp F programs

#print axioms features
#print axioms word_features
#print axioms integer
end Paper7.SparseScalar
