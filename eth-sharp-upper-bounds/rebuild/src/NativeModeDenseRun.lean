import NativeModeRetainedActualCallback
import T2ModeMachineSeedToSweepFused
import T2UniformResourceSweepReadout

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsActive NativeDfsControl.Files NativeBinary
open NativeDfsLeaf.MaskFile (mask)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata NativeSourceCount
open SharpETH.Compact.NeutralPadding
open SharpETH.Compact.T2ModeMachine (groups groups_pos)
open scoped Classical

/-- Exact within-branch semantics on the ordinary seed and physical word
order, with retained depth independent of the residual query's width. -/
def exactBranchEval (k : Nat) (a : BranchInput) (pos : 0<a.n) : BranchEvaluation :=
  let proto : PackedBranch := ⟨a.q,a.n,groups a.n,groups_pos pos,a.K k,fun _=>0⟩
  ⟨a,pos,fun j=>packedFibreScalar (proto.denote j) a.n⟩

theorem exactBranch_semantics (k : Nat) (a : BranchInput) (pos : 0<a.n)
    (j : Nat) : ((exactBranchEval k a pos).packed k).semantic j =
      packedFibreScalar (((exactBranchEval k a pos).packed k).denote j) a.n := rfl

theorem exactBranch_terminal (k : Nat) (a : BranchInput) (pos : 0<a.n)
    (arity : ∀ i : Fin a.q.rows.length, ∀ t ∈ a.q.rows.get i, t.card≤k) :
    let b := (exactBranchEval k a pos).packed k
    encode (a.n+1) (b.fold.acc b.fold.N) = mask (a.n+1) (sourceCount a.q) := by
  let b := (exactBranchEval k a pos).packed k
  have count := b.sweep_readout k a.retained rfl arity
    (fun j=>exactBranch_semantics k a pos j.val)
  change mask (a.n+1) (b.fold.acc b.fold.N).val = mask (a.n+1) (sourceCount a.q)

  change (b.fold.acc b.fold.N).val = sourceCount a.q at count
  rw [count]

/-- Resource constants already proved for the fixed actual padded
one-mode machine. They are independent of n, L, and the chosen visit. -/
structure ModeCostConstants where
  A : Nat
  e : Nat
  K : Nat
  B : Nat
  b : Nat
  C : Nat
  f : Nat
  Q : Nat
  r : Nat

def ModeCostConstants.p (c : ModeCostConstants) (u : RetainedPrecisionInput) :=
  let g := u.run.padded.graph
  c.A*(g.E+g.ell+History.declarationSize g+1)^c.e

def ModeCostConstants.u (c : ModeCostConstants) (a : RetainedPrecisionInput) :=
  c.B*(NativeVertexCall.inputCap a.run.padded.graph+1)^c.b

def ModeCostConstants.g (c : ModeCostConstants) (a : RetainedPrecisionInput) :=
  c.C*(a.source.length+1)^c.f

def ModeCostConstants.h (c : ModeCostConstants) (a : RetainedPrecisionInput) :=
  c.Q*(a.source.length+a.reply.word.length+1)^c.r

def ModeCostConstants.time (c : ModeCostConstants) (a : RetainedPrecisionInput)
    (k L : Nat) : ℝ :=
  let g := a.run.padded.graph
  (c.h a : ℝ)+((c.g a:ℝ)+1+(c.p a:ℝ)*(((2^(max (L*k) 1)+1)*c.u a:Nat)+1:ℝ)*
    (2:ℝ)^((c.K:ℝ)*CircuitBlocks.fee g.E (History.maximum g)))

def ModeCostConstants.radius (c : ModeCostConstants) (a : RetainedPrecisionInput) :=
  c.h a+max (c.g a) (c.p a+4096*c.u a)

/-- End-to-end semantic endpoint for a genuine measured dense branch.
The *remaining* assumptions are only source arity/syntax and numerical
domination of the true paid per-mode bounds; no frame data, answer
value, visited mode word, or subroutine run is supplied for free. -/
theorem actual_dense_branch_of_uniform_charges (k : Nat) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ cost : ModeCostConstants,
    ∃ I i A e B b C d F f G g O v : Nat,
      ∀ (a : BranchInput) (pos : 0<a.n) (L T W : Nat),
        (∀ i : Fin a.q.rows.length, ∀ t ∈ a.q.rows.get i, t.card≤k) →
        let s := ((exactBranchEval k a pos).packed k).sweep
        (∀ j (seat : j < s.fold.N),
          let visit := s.entrance j seat
          ∀ ok : visit.z.accepts,
            let x := visit.z.u.padInput ok a.n pos
            SourceSyntax x.a k L ∧ cost.time x k L≤T ∧ cost.radius x≤W) →
        let len := (s.fold.state 0).length
        let M := G*(len+2)^g
        let P := A*(len+2)^e
        let Q := B*(M+1)^b
        let R := C*(M+(len+1)+1)^d
        let S := F*(len+1)^f
        let init := I*(a.file.length+1)^i
        let last := O*(len+1)^v
        ∃ t ≤ init+1+(S+s.fold.N*(116*(len+1)+28*(P+1+R+Q+T)))+1+last,
          NativeDfsControl.FileCall.Returns Z z (Fields.word a.file)
            (Fields.word (mask (a.n+1) (sourceCount a.q))) t
            (max (max init (S+16*(max P (R+(Q+W))))) last) := by
  obtain ⟨D,o,Ac,ec,Kc,Bc,bc,Cc,fc,Qc,rc,mode⟩ :=
    actual_charged_padded_packed_scalar
  let cost : ModeCostConstants := ⟨Ac,ec,Kc,Bc,bc,Cc,fc,Qc,rc⟩
  obtain ⟨Z,z,I,i,A,e,B,b,C,d,F,f,G,g,O,v,branch⟩ :=
    BranchEvaluation.charged_branch k D o
  refine ⟨Z,z,cost,I,i,A,e,B,b,C,d,F,f,G,g,O,v,?_⟩
  intro a pos L T W arity
  dsimp only
  let x := exactBranchEval k a pos
  let s := (x.packed k).sweep
  intro cap
  have cb : ∀ j (seat : j<s.fold.N),
      let visit := s.entrance j seat
      visit.z.accepts → ∃ t≤T, NativeDfsControl.FileCall.Returns D o
        (Fields.word visit.z.env) (Fields.word visit.z.countReply) t W := by

    intro j seat
    dsimp only
    intro ok
    let visit := s.entrance j seat
    have hc := cap j seat ok
    obtain ⟨t,ht,run⟩ := mode visit.z.u ok a.n k L pos hc.1
    have hcost : (t:ℝ)≤cost.time (visit.z.u.padInput ok a.n pos) k L := ht
    have tf : (t:ℝ)≤(T:ℝ) := hcost.trans hc.2.1
    have nt : t≤T := by exact_mod_cast tf
    have tape := NativeDfsControl.Files.space_mono run hc.2.2
    change NativeDfsControl.FileCall.Returns D o
      (Fields.word visit.z.env) (Fields.word visit.z.countReply) t W at tape
    exact ⟨t,nt,tape⟩
  obtain ⟨t,ht,run⟩ := branch x T W cb

  have rd : encode (a.n+1) (s.fold.acc s.fold.N) = mask (a.n+1) (sourceCount a.q) :=
    exactBranch_terminal k a pos arity
  change NativeDfsControl.FileCall.Returns Z z (Fields.word a.file)
    (Fields.word (encode (a.n+1) (s.fold.acc s.fold.N))) t _ at run
  rw [rd] at run
  exact ⟨t,ht,run⟩

#print axioms exactBranch_semantics
#print axioms exactBranch_terminal
#print axioms actual_dense_branch_of_uniform_charges
end SharpETH.Compact.ModeTraversal
