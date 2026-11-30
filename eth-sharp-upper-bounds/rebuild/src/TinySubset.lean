import TrackedLocalCall
import Paper7.NativeDfsRootDirectFile

/-! Stream a local Möbius sum by the ordinary direct branch, with q
actual parallel edges and exactly 2^q physical root assignments.
No recurrence on a numeric size of that sum enters the caller bytes.
This includes q=0: the direct branch still evaluates the empty mask.
The callback's validity is explicit until scatter/parity handling is
built and checked for the same descriptor. -/
noncomputable section
set_option maxHeartbeats 900000
namespace SharpETH.Compact.TinySubset
open Paper7
open scoped BigOperators Polynomial
open NativeDfsActive NativeDfsLeaf NativeDfsLeaf.OwnerFile
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Data where
  q : ℕ
  p : ℕ
  ell : ℕ
  desc : List Bool

def Data.source (a : Data) : List Bool :=
  pair (tally a.q) (pair (tally a.p) (pair (tally a.ell) a.desc))

def Data.graph (a : Data) : OriginalGraph where
  E := a.q
  V := 1
  H := 1
  x := fun _ => 0
  y := fun _ => 0
  Y := fun _ => false
  X := fun _ => false
  s := a.q
  delta := a.q
  p := a.p
  ell := a.ell
  descriptor := a.desc

def Data.factor (a : Data) (entry : List Bool → Jet a.p a.ell) :
    Fin (a.graph.V+a.graph.H) → List Bool → Jet a.graph.p a.graph.ell :=
  Fin.addCases (fun _ bs => entry bs)
    (fun _ bs => (-1 : Jet a.p a.ell)^(bs.count false))

def Data.job (a : Data) (entry : List Bool → Jet a.p a.ell) :
    NativeDfsActive.Direct.Problem := localJob a.graph (a.factor entry)

def Data.zeroL (a : Data) : Fin a.graph.V := (0 : Fin 1)
def Data.zeroR (a : Data) : Fin a.graph.H := (0 : Fin 1)

theorem end_word (a : Data) (σ : Fin a.q→Bool) :
    NativeDfsNetwork.PortWords.word a.graph.x a.zeroL σ = List.ofFn σ ∧
    NativeDfsNetwork.PortWords.word a.graph.y a.zeroR σ = List.ofFn σ := by
  constructor <;> simp [native_sourceBits,sourceBits,portIds,Data.graph,Data.zeroL,Data.zeroR,List.finRange] <;> rfl

theorem row_left (a : Data) (f : List Bool → Jet a.p a.ell) (σ : Fin a.q→Bool) :
    rowEntry a.graph.x a.graph.y
      (fun j => a.factor f (Fin.castAdd a.graph.H j))
      (fun j => a.factor f (Fin.natAdd a.graph.V j)) σ
      (Fin.castAdd a.graph.H a.zeroL) = f (List.ofFn σ) := by
  rw [rowEntry,Fin.addCases_left,
    left_ports,(end_word a σ).1,Data.factor,Fin.addCases_left]

theorem row_right (a : Data) (f : List Bool → Jet a.p a.ell) (σ : Fin a.q→Bool) :
    rowEntry a.graph.x a.graph.y
      (fun j => a.factor f (Fin.castAdd a.graph.H j))
      (fun j => a.factor f (Fin.natAdd a.graph.V j)) σ
      (Fin.natAdd a.graph.V a.zeroR) =
      (-1 : Jet a.p a.ell)^((List.ofFn σ).count false) := by
  rw [rowEntry,Fin.addCases_right,
    right_ports,(end_word a σ).2,Data.factor,Fin.addCases_right]

theorem actual_pair (a : Data) (f : List Bool → Jet a.p a.ell) (σ : Fin a.q→Bool) :
    (∏ i : Fin (a.graph.V+a.graph.H),
      rowEntry a.graph.x a.graph.y
        (fun j => a.factor f (Fin.castAdd a.graph.H j))
        (fun j => a.factor f (Fin.natAdd a.graph.V j)) σ i) =
    f (List.ofFn σ) * (-1 : Jet a.p a.ell)^((List.ofFn σ).count false) := by
  rw [Fin.prod_univ_add]
  change (∏ i : Fin 1, _) * (∏ j : Fin 1, _) = _
  rw [Fin.prod_univ_one,Fin.prod_univ_one]
  exact congrArg₂ (· * ·) (row_left a f σ) (row_right a f σ)

def Data.value (a : Data) (f : List Bool → Jet a.p a.ell) : Jet a.p a.ell :=
  ∑ b ∈ Finset.range (2^a.q),
    let σ := List.ofFn (CircuitBlocks.Boundary.BlockEntry.digits a.q b)
    f σ * (-1 : Jet a.p a.ell)^(σ.count false)

theorem actual_value (a : Data) (f : List Bool → Jet a.p a.ell) :
    (a.job f).original = a.value f := by
  unfold Data.job
  rw [localJob_mask_sum]
  unfold Data.value
  apply Finset.sum_congr rfl
  intro b _
  exact actual_pair a f _

open NativePhysicalSlots.File NativeMoment in
private theorem raw_edges (a : Data) :
    a.graph.graph.raw = List.replicate (4*a.q) false := by
  unfold OriginalGraph.graph NativeDfsNetwork.BareGraph.Data.raw NativeGraphTrial.rawEdges
  unfold NativePhysicalSlots.File.geometry blocks
  have rec_ (i : ℕ) : edgeRow
      (NativeGraphTrial.endpoints a.graph.x a.graph.y) a.graph.Y a.graph.X i =
      List.replicate 4 false := by
    unfold edgeRow edgeIndex bitAt
    simp [NativeGraphTrial.endpoints,Data.graph,CircuitEncoding.Code.field]
    have z (w : ℕ) (j : Fin w) : FiniteThreshold.digits w 0 j = false := by
      induction w with
      | zero => exact j.elim0
      | succ w ih =>
        refine Fin.cases ?_ (fun i => ?_) j
        · change decide (2^w≤0)=false
          exact decide_eq_false (Nat.not_le_of_gt (Nat.two_pow_pos w))
        · change FiniteThreshold.digits w (0%2^w) i = false
          rw [Nat.zero_mod]
          exact ih i
    exact z _ _
  change (List.range a.q).flatMap (fun i => edgeRow (NativeGraphTrial.endpoints a.graph.x a.graph.y) a.graph.Y a.graph.X i) = _
  simp_rw [rec_]
  induction a.q with
  | zero => rfl
  | succ q ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,
      Nat.mul_succ,List.replicate_add]

private theorem zeroes : Prints id (fun w : List Bool => List.replicate w.length false) := by
  apply primitive _ _ (many source.size false)
  intro w
  exact many_ _ _ _ _ _ _ (Nat.le_succ w.length)

theorem printed_graph : Prints Data.source (fun a=>a.graph.source) := by
  let src := copy Data.source
  have num (i : Fin 7) : Prints Data.source (fun a=>tally (a.graph.fields i)) := by
    fin_cases i
    · exact src.first
    · exact constant Data.source (tally 1)
    · exact constant Data.source (tally 1)
    · exact src.first
    · exact src.first
    · exact src.second.first
    · exact src.second.second.first
  have header :=  tuple_written Data.source (fun a=>a.graph.fields) num
  have edges : Prints Data.source (fun a=>a.graph.graph.raw) := by
    apply ((src.first.tallyTimes 4).then_ (zeroes.reindex (fun a : Data => tally (4*a.q)))).congr
    intro a
    simp only [Function.comp_apply,tally,List.length_replicate]
    exact (raw_edges a).symm
  exact header.both (edges.both src.second.second.second)

theorem ordinary_signed (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ,
      ∀ (a : Data) (f : List Bool→Jet a.p a.ell) (T W : ℕ),
        (a.job f).valid D d T W →
        let P := C*(a.graph.source.length+1)^e
        ∃ t ≤ (2^a.q+1)*(P+784*3*T), FileCall.Returns Z o
          (Fields.word a.graph.source)
          (Fields.word (PermissionCoordinateInput.words a.p a.ell
            (finiteReads a.p a.ell (a.value f)))) t (P+256*W) := by
  obtain ⟨Z,o,C,e,run⟩ := NativeDfsActive.Direct.ordinary D d
  refine ⟨Z,o,C,e,?_⟩
  intro a f T W valid
  have actual := run (a.job f) T W valid
  rw [native_reply_words,actual_value] at actual
  exact actual

#print axioms end_word
#print axioms row_left
#print axioms row_right
#print axioms actual_pair
#print axioms actual_value
#print axioms printed_graph
#print axioms ordinary_signed
end SharpETH.Compact.TinySubset