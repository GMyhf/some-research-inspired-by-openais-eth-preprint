import T2LeftNeutralPad
import NativeModeABI
import NativeMeasuredD1

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive NativeDfsLeaf.OwnerFile PermissionCoordinateInput
open NativeDfsActive.History (maximum declarationSize)
open NativeDfsControl
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata
open scoped BigOperators

theorem pad_test_bound (p d : Nat) (b : Bool) :
    IsolatedProduct.qmax (padLeftJob p d b).script.exactJob ≤ 1 := by
  unfold IsolatedProduct.qmax
  apply Finset.sup_le
  intro i _
  let q := (padLeftJob p d b).script.query i
  have h := Finset.card_le_univ q.support
  have hs : (NativePhysicalSlots.slots q.item.flags).length=1 := by
    change (NativePhysicalSlots.slots padTest.flags).length=1
    exact congrArg List.length pad_slots
  change q.support.card ≤ 1
  simpa only [Fintype.card_fin,hs] using h

theorem padded_source_cap (a : Padded) (k L : Nat) (h : SourceSyntax a.a k L)
    (w : Fin a.graph.E → Bool) (i : Fin (a.graph.V+a.graph.H)) :
    (a.data w i).n ≤ max (L*k) 1 := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · refine Fin.addCases (m:=a.a.graph.V) (n:=a.padding) (fun j=>?_) (fun j=>?_) j
    · simp only [Padded.data,Padded.leftData,Fin.addCases_left,NativeVertexCall.Data.n]
      exact (native_left_budget a.a j (a.oldBits w) k L h).trans (le_max_left _ _)
    · simp only [Padded.data,Padded.leftData,Fin.addCases_left,Fin.addCases_right,NativeVertexCall.Data.n]
      exact (pad_test_bound a.a.p a.a.d (a.freshBit w j)).trans (le_max_right _ _)
  · refine Fin.addCases (m:=a.a.graph.H) (n:=a.padding) (fun j=>?_) (fun j=>?_) j
    · simp only [Padded.data,Padded.rightData,Fin.addCases_left,Fin.addCases_right,NativeVertexCall.Data.n]
      exact Nat.zero_le _
    · simp only [Padded.data,Padded.rightData,Fin.addCases_right,NativeVertexCall.Data.n]
      exact Nat.zero_le _

structure RetainedPaddedRun where
  a : Environment
  positive : 0<a.m.a.q.n
  prec : a.p=a.m.a.q.n+1
  scale : (retainedPad a).graph.s=(retainedPad a).graph.E
  degree : (retainedPad a).graph.delta=maximum (retainedPad a).graph

def RetainedPaddedRun.padded (a : RetainedPaddedRun) := retainedPad a.a

def RetainedPaddedRun.raw (a : RetainedPaddedRun) : NativeDfsActive.History.Raw.Input :=
  ⟨localJob a.padded.graph a.padded.eval,
    (retained_guards a.a a.positive a.prec).1,a.scale,a.degree⟩

def RetainedPaddedRun.result (a : RetainedPaddedRun) : List Bool :=
  words a.a.p (a.a.d+1) (finiteReads a.a.p (a.a.d+1)
    (localJob a.a.graph a.a.localEval).original)

/-- Once the genuine padded compact graph bytes have been emitted,
the same ordinary D1 run returns the full original jet byte-for-byte.
No lower bound on the original unpadded wire count is imposed. -/
theorem measured_padded_raw :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b : Nat,
      ∀ (a : RetainedPaddedRun) (k L : Nat), SourceSyntax a.a k L →
      let P := A*(a.padded.graph.E+a.padded.graph.ell+declarationSize a.padded.graph+1)^e
      let U := B*(NativeVertexCall.inputCap a.padded.graph+1)^b
      ∃ t : Nat,
        (t : ℝ) ≤ (P : ℝ)*(((2^(max (L*k) 1)+1)*U : Nat)+1 : ℝ)*
          (2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.padded.graph.E (maximum a.padded.graph)) ∧
        FileCall.Returns Z o (Fields.word a.raw.source) (Fields.word a.result) t (P+4096*U) := by
  obtain ⟨Z,o,A,e,K,B,b,run⟩ := NativeVertexCall.measured_d1 1
  refine ⟨Z,o,A,e,K,B,b,?_⟩
  intro a k L h
  obtain ⟨t,ht,cert⟩ := run a.raw a.padded.eval (max (L*k) 1)
    (padded_layout a.padded (max (L*k) 1) (padded_source_cap a.padded k L h))
    rfl (Nat.succ_pos a.a.d) (retained_guards a.a a.positive a.prec).2
  refine ⟨t,ht,?_⟩
  change FileCall.Returns Z o (Fields.word a.raw.source)
    (Fields.word (words a.a.p (a.a.d+1) (finiteReads a.a.p (a.a.d+1)
      (localJob a.padded.graph a.padded.eval).original))) t _ at cert
  rwa [padded_jet_exact a.padded] at cert

/-- Select exact internally measured parameters. Neither s nor delta
is present in the Raw.Input's source file handed to the actual D1. -/
def measuredEnv (a : Environment) : Environment :=
  {a with
    s := a.graph.E+a.m.a.q.n
    delta := maximum (retainedPad a).graph}

def makeRetainedRun (a : Environment) (hn : 0<a.m.a.q.n)
    (prec : a.p=a.m.a.q.n+1) : RetainedPaddedRun :=
  ⟨measuredEnv a,hn,prec,rfl,rfl⟩

theorem measuredEnv_original (a : Environment) :
    (localJob (measuredEnv a).graph (measuredEnv a).localEval).original =
      (localJob a.graph a.localEval).original := by
  rw [native_mask_value_sum (measuredEnv a),native_mask_value_sum a]
  rfl

theorem measuredEnv_result (a : Environment) (hn : 0<a.m.a.q.n)
    (prec : a.p=a.m.a.q.n+1) :
    (makeRetainedRun a hn prec).result =
      words a.p (a.d+1) (finiteReads a.p (a.d+1) (localJob a.graph a.localEval).original) := by
  change words a.p (a.d+1) (finiteReads a.p (a.d+1)
    (localJob (measuredEnv a).graph (measuredEnv a).localEval).original) = _
  rw [measuredEnv_original]

#print axioms measuredEnv_original
#print axioms measuredEnv_result


#print axioms pad_test_bound
#print axioms padded_source_cap
#print axioms measured_padded_raw
end SharpETH.Compact.NeutralPadding
