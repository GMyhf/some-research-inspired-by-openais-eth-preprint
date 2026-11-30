import Paper7.AlgebraPermissionMixedForm
import Paper7.AlgebraPermissionReceiverPromise
import Paper7.AlgebraPermissionSparseProductRank
import Paper7.AlgebraPermissionSparsePhaseRun

/-! Each mixed record is obtained from its actual finite-word receiver.
The same integral representative is used for its precision contract and
for its factorization over the coefficient field. -/
namespace Paper7.PermissionMixedModels
open Finset FinitePrecision PromisePrecision PermissionMixedForm SparseProductFeatures
open TruncatedProbeMenu (Base reduce)
variable {X Y O W L:Type} [CommRing O] [Field L]

def Represents (red:O→W) (φ:O→+*L) (F:X→Y→W) (n:ℕ):Prop:=
  ∃M:Matrix X Y O,(∀x y,red (M x y)=F x y) ∧ ∃B:Form X Y L,B.capacity=n ∧ ∀x y,value B x y=φ (M x y)

variable [Fintype X] [Fintype Y]
theorem factor (red:O→W) (φ:O→+*L) (F:X→Y→W) (n:ℕ)
    (matrix:∃M:Matrix X Y O,(∀x y,red (M x y)=F x y) ∧ Matrix.rank (fun (x:X) (y:Y)=>φ (M x y))≤n):Represents red φ F n:=by
  obtain ⟨M,eq_,rank⟩:=matrix
  exact ⟨M,eq_,fromRank _ n rank,rfl,fromRank_value _ n rank⟩

variable {I S:Type} {p:ℕ} {L_:List ℕ}
abbrev ints (p:ℕ):ℤ→Word p:=fun i=>(i:Word p)

theorem full {h:ℕ} {side:Fin h→ℕ} (msg:X→Box side) (F:Box side→Y→Word p)
    (code:∀y,Staged side L_ p (fun s=>F s y)):
    Represents (ints p) (Int.castRingHom ℚ) (fun x y=>F (msg x) y)
      (Fintype.card (ReceiverCells.Feature side (depthOfSchedule L_) p)):=by
  apply factor;exact ⟨_,ReceiverFeatures.matrix msg F L_ code⟩

theorem thin [Fintype S] [DecidableEq S] (raw:I→S→ℤ) (msg:X→S) (F:S→Y→Word p) (hd:DistinctRows raw)
    (code:∀y,Program raw L_ p (fun s=>F s y)):
    ∃c:Coordinates (scheduleOrder raw L_).toSubmodule,(∀i,c.depth i≤conductorBound raw hd) ∧
      Represents (ints p) (Int.castRingHom ℚ) (fun x y=>F (msg x) y) (Fintype.card (ReceiverPromise.Active c p)):=by
  obtain ⟨c,hc,M,word,rank⟩:=ReceiverPromise.actual msg F hd code
  exact ⟨c,hc,factor _ _ _ _ ⟨M,word,rank⟩⟩

theorem scalar [Fintype S] [Nonempty S] [DecidableEq S] (msg:X→S) (z:S→ℤ) (hp:0<p) (F:S→Y→Word p)
    (code:∀y,Program (fun _:Unit=>z) L_ p (fun s=>F s y)):
    Represents (ints p) (Int.castRingHom ℚ) (fun x y=>F (msg x) y) (2*p*SparseSchedule.bound 2 (p+L_.sum) L_):=
  factor _ _ _ _ (SparseScalar.integer msg z hp F code)

variable [Fintype I] [DecidableEq I] {T:I→Type} [∀i,Fintype (T i)] [∀i,Nonempty (T i)] [∀i,DecidableEq (T i)]
theorem cartesian (msg:X→(i:I)→T i) (z:∀i,T i→ℤ) (hp:0<p) (F:((i:I)→T i)→Y→Word p)
    (code:∀y,Program (fun i s=>z i (s i)) L_ p (fun s=>F s y)):
    Represents (ints p) (Int.castRingHom ℚ) (fun x y=>F (msg x) y) (Amount (Fintype.card I) 2 p L_):=
  factor _ _ _ _ (SparseProductRank.coordinates msg z hp F code)

theorem unramified [IsDomain O] [IsDiscreteValuationRing O] [Fintype (IsLocalRing.ResidueField O)] [DecidableEq (IsLocalRing.ResidueField O)]
    (prime:Irreducible (2:O)) (φ:O→+*L) (msg:X→(i:I)→T i) (z:∀i,T i→O) (hp:0<p)
    (F:((i:I)→T i)→Y→SmallBall.DVRWord O p)
    (code:∀y,SparseDVRProgram.Program (2:O) (fun i s=>z i (s i)) L_ p (fun s=>F s y)):
    Represents (SparseDVRProgram.red p) φ (fun x y=>F (msg x) y) (Amount (Fintype.card I) (Fintype.card (IsLocalRing.ResidueField O)) p L_):=
  factor _ _ _ _ (SparseProductRank.unramified prime φ msg z hp F code)

#print axioms full
#print axioms thin
#print axioms scalar
#print axioms cartesian
#print axioms unramified
end Paper7.PermissionMixedModels
