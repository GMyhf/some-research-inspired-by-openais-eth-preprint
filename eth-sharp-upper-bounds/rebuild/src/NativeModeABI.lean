import NativeModePreview
import NativeDescriptorLocalBudget
import Paper7.NativePublicBinaryFiles
import TrackGather
import NativeRootGeometryPrep
import NativeMeasuredD1

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7
open Menu (Wires)
open NativeDescriptorMonomials (NonemptyGroup derived_test_selector_budget)

def SourceSyntax (a : Environment) (k L : Nat) : Prop :=
  (∀ r∈a.m.a.q.rows, r.length≤L) ∧
  (∀ r∈a.m.a.q.rows, ∀ t∈r,t.card≤k)

theorem item_slot_cast {n m : Nat} (h : n=m) (a : NativeTestProjection.Item n) :
    (NativePhysicalSlots.slots (show NativeTestProjection.Item m from h ▸ a).flags).length =
      (NativePhysicalSlots.slots a.flags).length := by
  cases h
  rfl

theorem true_item_budget (a : Environment) (i : Fin a.m.a.J)
    (x : Wires a.m.a a.m.d→Bool) (k L : Nat) (hsyn : SourceSyntax a k L)
    (h : 0<(leftSourceBucket (a.inp i)).rowsBlock.set.card)
    (j : Fin ((NonemptyGroup.mk (leftSourceBucket (a.inp i)) h).more+1)) :
    (NativePhysicalSlots.slots (leftItem (a.inp i) x h j).flags).length≤L*k := by
  unfold leftItem
  rw [item_slot_cast]
  let g : NonemptyGroup := ⟨leftSourceBucket (a.inp i),h⟩
  let u := g.item j
  have mem : u.payload.row.ts∈a.m.a.q.rows := List.get_mem ..
  have B := derived_test_selector_budget u k (hsyn.2 _ mem)
  exact B.trans (Nat.mul_le_mul_right k (hsyn.1 _ mem))

set_option maxHeartbeats 800000 in
theorem native_left_budget (a : Environment) (i : Fin a.m.a.J)
    (x : Wires a.m.a a.m.d→Bool) (k L : Nat) (hsyn : SourceSyntax a k L) :
    IsolatedProduct.qmax (a.leftJob i x).script.exactJob≤L*k := by
  by_cases h : 0<(leftSourceBucket (a.inp i)).rowsBlock.set.card
  · rw [Environment.leftJob]
    try dsimp only
    rw [dif_pos h]
    let A := leftData (a.inp i) x a.p a.d a.m.a.q.input.length h
      (measured_terms_fit (a.inp i) x h)
    change IsolatedProduct.qmax A.script.exactJob≤L*k
    unfold IsolatedProduct.qmax
    apply Finset.sup_le
    intro j _
    let i' := (show Fin ((NonemptyGroup.mk (leftSourceBucket (a.inp i)) h).more+1) from j)
    let v := A.script.query j
    have hcap : v.support.card≤(NativePhysicalSlots.slots v.item.flags).length := by
      exact (Finset.card_le_univ v.support).trans_eq (Fintype.card_fin _)
    exact hcap.trans (true_item_budget a i x k L hsyn h i')
  · rw [Environment.leftJob]
    try dsimp only
    rw [dif_neg h]
    unfold IsolatedProduct.qmax
    apply Finset.sup_le
    intro j _
    let e := leftDataEmpty (a.inp i) x a.p a.d a.m.a.q.input.length
    change (NativeTestProjection.Query.mk e.g.totalWidth e.word
      (NativeEmptyGroup.item e.g.totalWidth)).job.selected.card≤L*k
    rw [NativeEmptyGroup.no_selection,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_layout_bound (a : Environment) (k L : Nat) (hsyn : SourceSyntax a k L) :
    ∀ (x : Wires a.m.a a.m.d→Bool) (i : Fin (a.graph.V+a.graph.H)),
      (a.data x i).n≤L*k := by
  intro x i
  -- Coerce only the index at the goal, not a dependent row with old dimensions.
  refine Fin.addCases (m := a.m.a.J) (n := a.m.a.J) (fun j=>?_) (fun j=>?_) i
  · simp only [Environment.data,Fin.addCases_left,NativeVertexCall.Data.n]
    exact native_left_budget a j x k L hsyn
  · simp only [Environment.data,Fin.addCases_right,NativeVertexCall.Data.n]
    exact Nat.zero_le _
def layout_with_syntax (a : Environment) (k L : Nat) (hsyn : SourceSyntax a k L) :
    NativeVertexCall.Layout a.graph a.localEval (L*k) :=
  layout_of_limit a (L*k) (actual_layout_bound a k L hsyn)

#print axioms true_item_budget
#print axioms native_left_budget
#print axioms actual_layout_bound
#print axioms layout_with_syntax
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata






set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

/-- Both sides use exactly the same measured J. With the original
compact wire count E this is the literal original graph archive width,
not a new upper bound or an assumed address width. -/
theorem descriptor_dimensions (src : Environment → List Bool)
    (J : Prints src (fun a=>tally a.m.a.J))
    (E : Prints src (fun a=>tally a.graph.E)) :
    Prints src (fun a=>pair (tally (a.graph.V+a.graph.H)) (tally a.graph.width)) := by
  let ns := fun a : Environment=>![a.m.a.J,a.graph.E]
  have vars (i : Fin 2) : Prints src (fun a=>tally (ns a i)) := by
    fin_cases i
    · exact J
    · exact E
  let cnt := (Term.var 0 : Term 2).plus (Term.var 0)
  let wid := (((Term.constant 14 : Term 2).times (.var 0)).plus ((Term.constant 24).times (.var 1))).plus (.constant 1)
  have c := term src (by decide:2≤252) ns vars cnt
  have b := term src (by decide:2≤252) ns vars wid
  apply (c.both b).congr
  intro a
  congr 1
  apply congrArg tally
  change Term.eval (ns a) wid = _
  simp only [wid,Term.plus,Term.eval,Bin.eval,Term.times_value,ns,Matrix.cons_val_zero,Matrix.cons_val_one]
  change 14*a.m.a.J+24*a.graph.E+1 = 7*(a.m.a.J+a.m.a.J)+24*a.graph.E+1
  omega
#print axioms descriptor_dimensions
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open NativeVertexIngress (Packet width_covers book_for payload)
open SharpETH.Compact.ActualTrack (gather gathered)

abbrev VertexSite := Environment × Nat

def descriptorSite (src : Environment → List Bool) (s : VertexSite) :=
  pair (src s.1) (tally s.2)

def descriptorStamp (s : VertexSite) :=
  stamp (List.ofFn (FiniteThreshold.digits s.1.graph.width (min (s.1.graph.V+s.1.graph.H) s.2)))
    (payload s.1.graph s.1.table s.2)

/-- Byte-exact stamp for one original combined vertex, consuming its
measured index and graph width and a uniformly generated packet. -/
theorem actual_descriptor_stamp (src : Environment → List Bool)
    (width : Prints src (fun a=>tally a.graph.width))
    (count : Prints src (fun a=>tally (a.graph.V+a.graph.H)))
    (packet : Computes (descriptorSite src)
      (fun s=>payload s.1.graph s.1.table s.2)) :
    Computes (descriptorSite src) descriptorStamp := by
  let base := descriptorSite src
  let p := copy base
  let w := p.first.then_ (width.reindex Prod.fst)
  let n := p.first.then_ (count.reindex Prod.fst)
  have c : Prints base (fun s=>tally (min (s.1.graph.V+s.1.graph.H) s.2)) :=
    ActualPascal.smaller n p.second
  have fits (s : VertexSite) : min (s.1.graph.V+s.1.graph.H) s.2<2^s.1.graph.width := by
    have b : s.1.graph.V+s.1.graph.H<s.1.graph.width := by
      change s.1.graph.V+s.1.graph.H<7*(s.1.graph.V+s.1.graph.H)+24*s.1.graph.E+1
      omega
    exact (min_le_left ..).trans_lt ((Nat.lt_two_pow_self (n:=s.1.graph.V+s.1.graph.H)).trans_le
      (Nat.pow_le_pow_right (by decide) b.le))
  have key := NativePublicNumbers.binary_from base (fun s=>s.1.graph.width)
    (fun s=>min (s.1.graph.V+s.1.graph.H) s.2) fits w c
  let v := fun s : VertexSite=>payload s.1.graph s.1.table s.2
  exact (key.computes.both packet).then_
    (annotated (fun s : VertexSite=>CircuitEncoding.Code.field s.1.graph.width
      (min (s.1.graph.V+s.1.graph.H) s.2)) v).computes

/-- Gather exactly one keyed packet per genuine original combined vertex.
This theorem is the machine composition rule; the actual payload producer
must be independently constructed, not supplied as a table. -/
theorem actual_descriptor_gather (src : Environment → List Bool)
    (width : Prints src (fun a=>tally a.graph.width))
    (count : Prints src (fun a=>tally (a.graph.V+a.graph.H)))
    (positive : ∀ a : Environment, 0<a.graph.V+a.graph.H)
    (packet : Computes (descriptorSite src)
      (fun s=>payload s.1.graph s.1.table s.2)) :
    Computes src Environment.descriptor := by
  let size := fun a : Environment=>a.graph.V+a.graph.H
  have more_ : Prints src (fun a=>tally (size a-1)) := by
    apply ((count.both (constant src [true])).then_
      (difference (fun a : Environment=>tally (size a)) (fun _=>[true]))).congr
    intro a
    simp [tally]
  let go := gather src (fun a=>size a-1) (fun a j=>descriptorStamp (a,j))
    (actual_descriptor_stamp src width count packet)
  apply (((more_.both (copy src)).computes).then_ go).congr
  intro a
  change gathered (fun a j=>descriptorStamp (a,j)) a (size a-1+1) = a.descriptor
  rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr (positive a))]
  change gathered (fun a j=>descriptorStamp (a,j)) a (a.graph.V+a.graph.H) = a.graph.descriptor
  rw [sealed]
  unfold gathered book_for book frames
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  unfold descriptorStamp
  rw [min_eq_right (Nat.le_of_lt (List.mem_range.mp hi))]

#print axioms actual_descriptor_stamp
#print axioms actual_descriptor_gather
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive
open RawMenu (RootInput)

def Environment.rootInput (a : Environment) (descriptor : List Bool) :
    RootInput :=
  ⟨⟨a.m.a,a.m.d⟩,a.s,a.delta,a.p,a.d+1,descriptor⟩

def Environment.initial (a : Environment) := (a.rootInput []).src

theorem measured_empty_frame :
    Computes Environment.initial (fun a=>(a.shape []).source) :=
  RawMenu.physically_framed.reindex (fun a : Environment=>a.rootInput [])

theorem measured_exact_dimensions :
    Computes Environment.initial (fun a=>pair
      (tally (a.graph.V+a.graph.H)) (tally a.graph.width)) := by
  let S := fun a : Environment=>(a.shape []).source
  let f := copy S
  have J : Prints S (fun a=>tally a.m.a.J) := f.first.second.first
  have E : Prints S (fun a=>tally a.graph.E) := f.first.first
  exact measured_empty_frame.then_ (descriptor_dimensions S J E).computes

/-- Composes the same ordinary layout producer with exact CP74 framing.
The empty-descriptor geometry pass only measures the headers and need
not be retained; the endpoint certifies the genuine descriptor bytes. -/
theorem emits_measured_native_root
    (descriptor : Computes Environment.initial Environment.descriptor) :
    Computes Environment.initial (OriginalGraph.source ∘ Environment.graph) := by
  let h := copy Environment.initial
  have source : Computes Environment.initial (fun a=>(a.rootInput a.descriptor).src) :=
    h.first.computes.both (descriptor.both h.second.second.computes)
  exact source.then_ (RawMenu.physically_framed.reindex
    (fun a : Environment=>a.rootInput a.descriptor))

#print axioms measured_empty_frame
#print axioms measured_exact_dimensions
#print axioms emits_measured_native_root
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeDfsActive.History (maximum)
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- Input preconditions of CP74's ordinary positive-wire D1 branch.
The source accepted by the D1 machine does not carry s or delta.
The zero-wire case is paid by the separate real direct callback. -/
structure ActiveMode (c : Nat) where
  a : Environment
  edges : 0<a.graph.E
  scale : a.graph.s=a.graph.E
  degree : a.graph.delta=maximum a.graph
  cap : a.graph.p≤c*(a.graph.E+1)

def ActiveMode.raw {c : Nat} (a : ActiveMode c) :
    NativeDfsActive.History.Raw.Input :=
  ⟨localJob a.a.graph a.a.localEval,a.edges,a.scale,a.degree⟩

theorem actual_bare_projection (c : Nat) :
    Prints (fun a : ActiveMode c=>a.a.graph.source) (fun a=>a.raw.source) := by
  let S := fun a : ActiveMode c=>a.a.graph.source
  let p := copy S
  have fields (i : Fin 5) :
      Prints S (fun a=>tally (a.raw.numbers i)) := by
    fin_cases i
    · exact p.first.first
    · exact p.first.second.first
    · exact p.first.second.second.first
    · exact p.first.second.second.second.second.second.first
    · exact p.first.second.second.second.second.second.second.first
  have packed : Prints S (fun a=>a.raw.source) :=
    (tuple_written S (fun a=>a.raw.numbers) fields).both p.second
  exact packed

#print axioms actual_bare_projection
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


