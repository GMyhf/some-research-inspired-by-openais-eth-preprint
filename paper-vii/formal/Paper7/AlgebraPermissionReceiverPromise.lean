import Paper7.AlgebraPermissionReceiverSharp
import Paper7.FinitePrecisionPromiseDecision

/-! On the actual (possibly correlated) attained messages, the stage order
and its Smith coordinates are those derived from the integer inputs. Every
legal receiver has common integral row features at the nonzero precision
layers of this order. -/
namespace Paper7.ReceiverPromise
open Finset FinitePrecision PromisePrecision
variable {I S X Y:Type} [Fintype S] [DecidableEq S] {raw:I→S→ℤ} {L:List ℕ} {p:ℕ}
variable (c:Coordinates (scheduleOrder raw L).toSubmodule)
abbrev Active (p:ℕ):={i:S//c.depth i<p}

noncomputable def coeff (f:S→Word p):S→Word p:=wordMap c.change.toLinearMap p f
noncomputable def row (i:S):S→Word p:=wordMap c.change.symm.toLinearMap p (Pi.single i 1)

omit [Fintype S] [DecidableEq S] in
theorem erased (f:S→Word p) (hf:Program raw L p f) (i:S) (hi:¬c.depth i<p):coeff c f i=0:=by
  have d:=(program_coordinate_test raw L p f c).mp hf i
  rw [min_eq_right (by omega)] at d
  have h:=(ZMod.natCast_eq_zero_iff _ _).mpr d
  exact (ZMod.natCast_zmod_val _).symm.trans h

theorem expand (f:S→Word p) (hf:Program raw L p f) (x:S):
    f x=∑i:Active c p,row c i.val x*coeff c f i.val:=by
  classical
  let z:=coeff c f
  have decomp:z=∑i:S,z i • (Pi.single i (1:Word p):S→Word p):=by
    funext j;simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  let V:=wordMap c.change.symm.toLinearMap p
  have inv:=congrArg V decomp
  change V z=_ at inv
  rw [show V z=f from word_inverse c.change p f,map_sum] at inv
  simp only [map_smul] at inv
  have plain:=congrFun inv x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at plain
  rw [plain,←Fintype.sum_subtype_add_sum_subtype (fun i=>c.depth i<p)]
  have dead:(∑i:{i:S//¬c.depth i<p},z i.val*V (Pi.single i.val 1) x)=0:=by
    apply sum_eq_zero;intro i _;simp [z,erased c f hf i.val i.property]
  rw [dead,add_zero];apply sum_congr rfl;intro i _;exact mul_comm _ _

noncomputable def basis (p:ℕ) (i:Active c p) (x:S):ℤ:=(row c i.val x:Word p).val
noncomputable def amplitude (f:S→Word p) (i:Active c p):ℤ:=(coeff c f i.val).val

theorem represents (f:S→Word p) (hf:Program raw L p f) (x:S):
    ((∑i:Active c p,basis c p i x*amplitude c f i:ℤ):Word p)=f x:=by
  simp only [basis,amplitude,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (expand c f hf x).symm

theorem matrix [Fintype X] [Fintype Y] (msg:X→S) (F:S→Y→Word p) (legal:∀y,Program raw L p (fun x=>F x y)):
    ∃K:Matrix X Y ℤ,(∀x y,(K x y:Word p)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>(K x y:ℚ))≤Fintype.card (Active c p):=by
  let K:Matrix X Y ℤ:=fun x y=>∑i:Active c p,basis c p i (msg x)*amplitude c (fun s=>F s y) i
  refine ⟨K,fun x y=>represents c _ (legal y) _,?_⟩
  let U:Matrix X (Active c p) ℚ:=fun x i=>basis c p i (msg x)
  let V:Matrix (Active c p) Y ℚ:=fun i y=>amplitude c (fun s=>F s y) i
  have h:(fun (x:X) (y:Y)=>(K x y:ℚ))=U*V:=by
    ext x y;simp [K,U,V,Matrix.mul_apply]
  rw [h];exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

theorem actual [Fintype X] [Fintype Y] (msg:X→S) (F:S→Y→Word p) (hd:DistinctRows raw)
    (legal:∀y,Program raw L p (fun s=>F s y)):
    ∃c:Coordinates (scheduleOrder raw L).toSubmodule,(∀i,c.depth i≤conductorBound raw hd) ∧
      ∃K:Matrix X Y ℤ,(∀x y,(K x y:Word p)=F (msg x) y) ∧
        Matrix.rank (fun (x:X) (y:Y)=>(K x y:ℚ))≤Fintype.card (Active c p):=by
  obtain ⟨d,hh⟩:=PromisePrecision.schedule_coordinates raw hd L
  exact ⟨d,hh,matrix d msg F legal⟩

#print axioms expand
#print axioms matrix
#print axioms actual
end Paper7.ReceiverPromise
