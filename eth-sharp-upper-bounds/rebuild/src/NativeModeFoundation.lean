import NativeModePreview
import NativeSharpAdapter
import NativeIncidenceRowCount
import NativeGraphDim
import Paper7.NativeDfsLeafMaskFile

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact
open Paper7 PermissionCoordinateInput

theorem reply_same_jet (p ell : Nat) (v w : Jet p ell)
    (h : words p ell (finiteReads p ell v)=words p ell (finiteReads p ell w)) :
    v=w := by
  have eq (i : Fin ell) : finiteReads p ell v i.val=finiteReads p ell w i.val := by
    let x := words p ell (finiteReads p ell v)
    let y := words p ell (finiteReads p ell w)
    have u := PermissionCoordinateInput.field p ell 0 i.val (finiteReads p ell v)
      (NativeBinary.memory x) i.isLt (NativeBinary.memory_view x)
    have z := PermissionCoordinateInput.field p ell 0 i.val (finiteReads p ell w)
      (NativeBinary.memory y) i.isLt (NativeBinary.memory_view y)
    have e : x=y := h
    rw [←e] at z
    have code := u.symm.trans z
    simp only [NativeBinary.encode,NativeBinary.low_digits,←lowBits_matches_native] at code
    letI : NeZero (2^p : Nat) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
    apply ZMod.val_injective
    have vb := ZMod.val_lt (finiteReads p ell v i.val)
    have wb := ZMod.val_lt (finiteReads p ell w i.val)
    rw [← lowNum_lowBits vb,←lowNum_lowBits wb,code]
  have t : finiteReads p ell v=finiteReads p ell w := by
    funext i
    by_cases hi : i<ell
    · exact eq ⟨i,hi⟩
    · simp only [finiteReads,dif_neg hi]
  rw [←native_input_roundtrip p ell v,←native_input_roundtrip p ell w,t]

#print axioms reply_same_jet
end SharpETH.Compact


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsActive NativeDfsLeaf.OwnerFile PermissionCoordinateInput
open Menu (Wires)
open scoped BigOperators

theorem native_eval_matches_value (a : Environment) (x : Wires a.m.a a.m.d→Bool)
    (i : Fin (a.m.a.J+a.m.a.J)) :
    a.localEval i (a.ports x i)=a.dataValue x i := by
  have h := (actual_local_semantic a x i).symm.trans (known_response a x i)
  rw [ports_independent] at h
  exact reply_same_jet _ _ _ _ h

/-- The actual D1 target is the exact sum over the whole Boolean
cube of compact physical root wires, with genuine local replies.
A separate lemma reindexes this sum to the source supports and
eliminates padded invalid rank addresses. -/
theorem native_mask_value_sum (a : Environment) :
    (localJob a.graph a.localEval).original =
      ∑ b ∈ Finset.range (2^a.graph.E),
        ∏ i : Fin (a.graph.V+a.graph.H),
          a.dataValue (CircuitBlocks.Boundary.BlockEntry.digits a.graph.E b) i := by
  rw [localJob_mask_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  let x := CircuitBlocks.Boundary.BlockEntry.digits a.graph.E b
  have C := combined_port (localJob a.graph a.localEval).geom a.localEval x i
  exact C.trans (native_eval_matches_value a x i)

#print axioms native_eval_matches_value
#print axioms native_mask_value_sum
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact
open Paper7
open scoped BigOperators

/-- This is the physical little-endian mask convention of the
original CP74 root, with an exact inverse rather than only cardinality. -/
def nativeMasks (E : Nat) : Fin (2^E) ≃ (Fin E→Bool) where
  toFun b := CircuitBlocks.Boundary.BlockEntry.digits E b.val
  invFun x := ⟨lowNum (List.ofFn x),by
    have h := lowNum_range (List.ofFn x)
    rwa [List.length_ofFn] at h⟩
  left_inv b := by
    apply Fin.ext
    change lowNum (List.ofFn (CircuitBlocks.Boundary.BlockEntry.digits E b.val)) = b.val
    unfold CircuitBlocks.Boundary.BlockEntry.digits
    rw [←lowBits_matches_native,lowNum_lowBits b.isLt]
  right_inv x := by
    apply List.ofFn_injective
    change List.ofFn (CircuitBlocks.Boundary.BlockEntry.digits E (lowNum (List.ofFn x))) = _
    unfold CircuitBlocks.Boundary.BlockEntry.digits
    rw [←lowBits_matches_native]
    simpa only [List.length_ofFn] using lowBits_lowNum (List.ofFn x)

theorem physical_mask_sum {R : Type} [AddCommMonoid R] (E : Nat) (F : (Fin E→Bool)→R) :
    (∑ b ∈ Finset.range (2^E), F (CircuitBlocks.Boundary.BlockEntry.digits E b)) =
      ∑ x : Fin E→Bool, F x := by
  rw [← Fin.sum_univ_eq_sum_range (fun b => F (CircuitBlocks.Boundary.BlockEntry.digits E b))]
  apply Fintype.sum_equiv (nativeMasks E)
  intro b
  rfl

#print axioms nativeMasks
#print axioms physical_mask_sum
end SharpETH.Compact


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7
open scoped BigOperators

abbrev digitWidth (K : Nat) := Nat.clog 2 (K+1)

def legal {I : Type} [Fintype I] (N : I→Nat) (K : Nat) (d : I→Nat) :=
  (∀ q,d q≤N q) ∧ (∑ q,d q)≤K

def Word (I : Type) (K : Nat) := I→Fin (digitWidth K)→Bool

def readMode {I : Type} {K : Nat} (w : Word I K) (q : I) : Nat :=
  ((nativeMasks (digitWidth K)).symm (w q)).val

theorem input_le_radix (K : Nat) : K+1≤2^(digitWidth K) :=
  Nat.le_pow_clog (by decide) (K+1)

theorem legal_digit_bound {I : Type} [Fintype I] (N : I→Nat) (K : Nat)
    (d : I→Nat) (h : legal N K d) (q : I) :
    d q<2^(digitWidth K) := by
  classical
  have u : d q≤∑ i,d i := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ q)
  exact (Nat.lt_succ_of_le (u.trans h.2)).trans_le (input_le_radix K)

/-- Valid rectangles may contain spare addresses. This transport is exact
after legality and sum-cap cleanup, including K=0 where the sole letter
is a zero-length binary word and neither slicing nor decoding divides
by its width. -/
def legalModes {I : Type} [Fintype I] (N : I→Nat) (K : Nat) :
    {d // legal N K d} ≃ {w : Word I K // legal N K (readMode w)} where
  toFun u :=
    ⟨fun q=>nativeMasks (digitWidth K) ⟨u.val q,legal_digit_bound N K u.val u.property q⟩,by
      have h : readMode (fun q=>nativeMasks (digitWidth K)
        ⟨u.val q,legal_digit_bound N K u.val u.property q⟩) = u.val := by
        funext q
        unfold readMode
        rw [Equiv.symm_apply_apply]
      rw [h]
      exact u.property⟩
  invFun w := ⟨readMode w.val,w.property⟩
  left_inv u := by
    apply Subtype.ext
    funext q
    change ((nativeMasks (digitWidth K)).symm
       (nativeMasks (digitWidth K) ⟨u.val q,legal_digit_bound N K u.val u.property q⟩)).val=u.val q
    rw [Equiv.symm_apply_apply]
  right_inv u := by
    apply Subtype.ext
    funext q
    change nativeMasks (digitWidth K) ((nativeMasks (digitWidth K)).symm (u.val q))=u.val q
    exact Equiv.apply_symm_apply _ _
theorem exclusive_zero_digit {I : Type} (w : Word I 0) (q : I) :
    readMode w q=0 := by
  have h := ((nativeMasks (digitWidth 0)).symm (w q)).isLt
  have e : 2^(digitWidth 0)=1 := by rw [digitWidth,Nat.zero_add,Nat.clog_one_right,pow_zero]
  exact Nat.lt_one_iff.mp (h.trans_le e.le)
#print axioms legal_digit_bound
#print axioms legalModes
#print axioms exclusive_zero_digit
end SharpETH.Compact.ModeTraversal




set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeIncidenceEnvelope
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure BranchInput where
  n : Nat
  q : Query
  retained : q.n≤n

def BranchInput.file (a : BranchInput) := pair (tally a.n) a.q.input

def BranchInput.K (a : BranchInput) (k : Nat) := k*(a.q.rows.length+2*a.n)

def BranchInput.width (a : BranchInput) (k : Nat) := Nat.clog 2 (a.K k+1)

theorem measured_K (k : Nat) :
    Computes BranchInput.file (fun a=>tally (a.K k)) := by
  let p := copy BranchInput.file
  let n := p.first.computes
  let r := p.second.computes.then_ (computes_row_tally.reindex BranchInput.q)
  let src := fun a : BranchInput=>pair (tally a.q.rows.length) (tally a.n)
  have prep : Computes BranchInput.file src := r.both n
  let vars := fun a : BranchInput=>![a.q.rows.length,a.n]
  have args (i : Fin 2) : Prints src (fun a=>tally (vars a i)) := by
    fin_cases i
    · exact (copy src).first
    · exact (copy src).second
  let t := ((Term.constant k : Term 2).times
    ((Term.var 0).plus ((Term.var 1).plus (Term.var 1))))
  have run := term src (by decide:2≤252) vars args t
  apply (prep.then_ run.computes).congr
  intro a
  apply congrArg tally
  change Term.eval (vars a) t = a.K k
  simp only [t,Term.times_value,Term.plus,Term.eval,Bin.eval,vars,
    Matrix.cons_val_zero,Matrix.cons_val_one,BranchInput.K]
  congr 1
  omega

/-- Measured digit size is zero when K=0 and otherwise is the true
ceil-log width. It counts representations, not the degree indices
as unbounded unary numbers. -/
theorem measured_digit_width (k : Nat) :
    Computes BranchInput.file (fun a=>tally (a.width k)) := by
  apply ((measured_K k).then_ (NativeBucket.Width.reads_dimension.reindex
    (fun a : BranchInput=>a.K k))).congr
  intro a
  exact congrArg tally ((NativeBucket.Width.clog_size (a.K k)).symm)

theorem measured_schedule_header (k : Nat) :
    Computes BranchInput.file (fun a=>pair (tally (a.K k))
      (pair (tally (a.width k)) (pair (tally (a.n+1)) (tally (a.n+1))))) :=
  (measured_K k).both ((measured_digit_width k).both
    (((copy BranchInput.file).first.successor.both ((copy BranchInput.file).first.successor)).computes))

#print axioms measured_K
#print axioms measured_digit_width
#print axioms measured_schedule_header
end SharpETH.Compact.ModeTraversal


set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open NativeDfsLeaf.MaskFile (Cursor mask advanced)

/-- Counter indexes are proof variables, never unary tape records. The
machine carries the packed fixed-width little-endian counter and the
original byte payload only. -/
structure PackedCounter where
  cargo : List Bool
  width : Nat
  index : Nat
  fits : index < 2^width

def PackedCounter.file (a : PackedCounter) := pair a.cargo (mask a.width a.index)

def PackedCounter.next (a : PackedCounter) :=
  pair a.cargo (decide (a.index+1=2^a.width)::mask a.width (a.index+1))

theorem actual_mode_advance :
    Prints PackedCounter.file PackedCounter.next := by
  let p := copy PackedCounter.file
  let x := fun a : PackedCounter=>(⟨a.width,a.index,a.fits⟩ : Cursor)
  exact p.first.both (p.second.then_ (advanced.reindex x))

theorem zero_width_once (a : PackedCounter) (h : a.width=0) :
    a.next=pair a.cargo [true] := by
  have q := a.fits
  rw [h] at q
  change a.index<1 at q
  unfold PackedCounter.next
  rw [h, Nat.lt_one_iff.mp q]
  rfl

#print axioms actual_mode_advance
#print axioms zero_width_once
end SharpETH.Compact.ModeTraversal

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open scoped BigOperators

variable {U I : Type} [Fintype I] [DecidableEq I]

def modeOf (owner : U→I) (S : Finset U) (i : I) :=
  (S.filter (fun u=>owner u=i)).card

theorem mode_cardinality (owner : U→I) (S : Finset U) :
    (∑ i,modeOf owner S i)=S.card := by
  simpa only [modeOf,Finset.mem_univ,Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset I) owner

variable [Fintype U]

theorem mode_budget_iff (owner : U→I) (S : Finset U) (K : Nat) :
    legal (modeOf owner Finset.univ) K (modeOf owner S) ↔ S.card≤K := by
  unfold legal
  rw [mode_cardinality]
  constructor
  · exact fun h=>h.2
  · intro b
    exact ⟨fun i=>Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),b⟩

/-- Every active source support enters exactly one feasible degree vector.
This is a statement about the exact indices, not just a bound on the
number of syntactically formed record words. -/
theorem unique_source_mode (owner : U→I) (S : Finset U) (K : Nat) (h : S.card≤K) :
    ∃! d : I→Nat, legal (modeOf owner Finset.univ) K d ∧ ∀ i,d i=modeOf owner S i := by
  refine ⟨modeOf owner S,⟨(mode_budget_iff owner S K).mpr h,fun _=>rfl⟩,?_⟩
  intro x hx
  exact funext hx.2

#print axioms mode_cardinality
#print axioms mode_budget_iff
#print axioms unique_source_mode
end SharpETH.Compact.ModeTraversal

