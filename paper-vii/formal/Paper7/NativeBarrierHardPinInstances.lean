import Paper7.NativeBarrierHardPinTerminal
import Paper7.MatchingCircuit
import Paper7.FinitePrecisionStreamBox

namespace Paper7.NativeHardPins.Original
open CircuitEncoding SharedCircuit
def relabel (f:I→J):{k:ℕ}→Program (Op I) k→Program (Op J) k
  | _,.empty=>.empty
  | _,.push p g=>.push (relabel f p) (g.rename (Sum.map f id))
theorem relabeled (f:I→J) (p:Program (Op I) k) (x:J→Bool):
    (relabel f p).run (Op.value x)=p.run (Op.value (x∘f)):=by
  induction p with
  | empty=>rfl
  | push p g h=>
    simp only [relabel,Program.run,h,Op.value,Op.renamed]
    have eq: (Sum.elim x (p.run (Op.value (x∘f)))∘Sum.map f id)=Sum.elim (x∘f) (p.run (Op.value (x∘f))):=by funext i;cases i <;>rfl
    rw [eq]
def named (e:I≃Fin w) (c:TruthComposition.Circuit I):Circuit (Fin w):=
  let p:=fromTruth c;⟨p.gates,relabel e p.table,Sum.map e id p.output⟩
theorem named_eval (e:I≃Fin w) (c:TruthComposition.Circuit I) (x:I→Bool):
    (named e c).eval (x∘e.symm)=c.eval x:=by
  let p:=fromTruth c;have eq:(x∘e.symm)∘e=x:=by funext i;simp
  change Sum.elim (x∘e.symm) ((relabel e p.table).run (Op.value (x∘e.symm))) (Sum.map e id p.output)=_
  rw [relabeled,eq,←(fromTruth_exact c x).2];change _=Sum.elim x (p.table.run (Op.value x)) p.output
  cases p.output <;>simp

theorem m3 (src dst:Fin w→Fin N) (out incoming:Fin N→List (Fin w)) (root:Fin N) (x:Fin w→Bool)
    (hout:∀v i,i∈out v↔src i=v) (hin:∀v i,i∈incoming v↔dst i=v):
    let c:=fromTruth (MatchingCircuit.hamiltonian src out incoming root)
    NativeNetwork.contraction (network (R:=ℤ) c (fun i=>some (x i)))=1 ↔
      ∃hz:MatchingPermutation.Cover src dst x,(MatchingPermutation.perm src dst x hz).IsCycleOn Set.univ:=by
  dsimp only;rw [pinned,(fromTruth_exact _ _).2,←MatchingCircuit.hamiltonian_correct src dst out incoming hout hin root x]
  cases (MatchingCircuit.hamiltonian src out incoming root).eval x <;>decide

theorem m4 (s:ℕ) (x:UniversalExecution.Input s→Bool) {R:Type} [CommRing R]:
    let p:=UniversalOutput.verifier s;let e:=SerializedBox.universalNames s
    NativeNetwork.contraction (network (R:=R) (named e p) (fun i=>some (x (e.symm i))))=((p.eval x).toNat:R):=by
  dsimp only
  exact (pinned (R:=R) (named (SerializedBox.universalNames s) (UniversalOutput.verifier s)) (x∘(SerializedBox.universalNames s).symm)).trans (congrArg (fun b:Bool=>(b.toNat:R)) (named_eval _ _ x))

theorem m4_description (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool) {R:Type} [CommRing R]:
    let e:=SerializedBox.universalNames s;let v:=UniversalSemantics.assignment (UniversalOutput.description p o) x
    NativeNetwork.contraction (network (R:=R) (named e (UniversalOutput.verifier s)) (fun i=>some (v (e.symm i))))=
      (((p.run (BoolGate.interpret x) o).toNat):R):=by
  dsimp only;rw [m4,UniversalOutput.correct]

end Paper7.NativeHardPins.Original
#print axioms Paper7.NativeHardPins.Original.m3
#print axioms Paper7.NativeHardPins.Original.m4_description

