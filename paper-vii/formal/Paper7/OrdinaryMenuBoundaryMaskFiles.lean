import Paper7.OrdinaryMenuBoundarySlotRanks

/-! Compute the oriented-cell and reserved-wire masks directly from a
source CNF and a public packet slot. The inner wire-class scan uses
the actual source ordinal selected by the outer scan. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open LiteralFiles SourceSeats SourceFormula NativePhysicalSlots
open scoped Classical
attribute [local irreducible] Prints Computes
def raw (q : Slot) := pair (LiteralFiles.source q.p) (tally q.geo.ord.val)
theorem geometry : Prints raw (SeatFiles.Entry.source∘Slot.geo) := by
  let start := copy raw
  have a := start.first.then_ (dim_.reindex Slot.p)
  have b := start.first.then_ (copy_file.reindex Slot.p)
  have w := start.first.then_ (label_file.reindex Slot.p)
  have l := start.first.then_ (length_file.reindex Slot.p)
  exact ((a.both b).both (w.both l)).both start.second
theorem wireWidth : Num raw (fun q=>q.wireNames.n) := (copy raw).first.then_ (wire_count.reindex Slot.p)
abbrev AtWire := At (fun q:Slot=>q.wireNames.n)
def wireSite := indexed raw (fun q:Slot=>q.wireNames.n)
def atEdge (z : AtWire) : Edge := ⟨z.1.p,z.2⟩
theorem bytes : Prints wireSite (wireFile∘atEdge) := (copy wireSite).first.first.both (copy wireSite).second
private theorem keyDecision {a r:ℕ} (q k:(Fin a→Fin r)×(Fin a→Fin r)):
    (decide ((finFunctionFinEquiv q.1).val=(finFunctionFinEquiv k.1).val) &&
     decide ((finFunctionFinEquiv q.2).val=(finFunctionFinEquiv k.2).val))=decide (q=k):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,h⟩
    exact Prod.ext (finFunctionFinEquiv.injective (Fin.ext l)) (finFunctionFinEquiv.injective (Fin.ext h))
  · rintro rfl
    exact ⟨rfl,rfl⟩
theorem cellFlag : Flag wireSite (fun z:AtWire=>z.1.hostMask z.2) := by
  let coord := (copy wireSite).first.then_ (geometry.reindex Sigma.fst)
  let s := fun z:AtWire=>z.1.geo
  have l := bytes.then_ ((wire_labels false).reindex atEdge)
  have r := bytes.then_ ((wire_labels true).reindex atEdge)
  have u := coord.then_ ((SeatFiles.Entry.oriented true).reindex s)
  have v := coord.then_ ((SeatFiles.Entry.oriented false).reindex s)
  apply (ChoiceGrid.and_ (Capped.totalize (equals l.computes u.computes)) (Capped.totalize (equals r.computes v.computes))).congr
  intro z
  apply congrArg (fun b:Bool=>[b])
  exact keyDecision (z.1.K (z.1.wireNames.name z.2)) z.1.class_
theorem hostBank : Prints raw (fun q=>List.ofFn q.hostMask) :=
  vector raw (fun q=>q.wireNames.n) hostMask wireWidth cellFlag
theorem classWidth : Num raw (fun q=>q.wires_.n) :=
  (MaskFiles.cardinal hostMask wireWidth hostBank).congr (fun q=>congrArg tally q.host_count.symm)

theorem encodedZero (u : Option ℕ) : encode u=0 ↔ u=none := by cases u <;>simp [encode]
theorem encodedSome (u : Option ℕ) (n : ℕ) : encode u=n+1 ↔ u=some n := by cases u <;>simp [encode]
theorem seatCode : Num raw (fun q=>markCode (seatMark q.z)+1) := by
  let group := geometry.then_ (SeatFiles.Entry.blockNum.reindex Slot.geo)
  let slot := geometry.then_ (SeatFiles.Entry.slot.reindex Slot.geo)
  have num : Num raw (fun q=>q.z.1.2.1.val) := by
    apply (Capped.totalize (quot group.computes (const raw 4) (fun _=>by decide))).congr
    intro q
    apply congrArg tally
    change (q.z.1.2.2.val+4*q.z.1.2.1.val)/4=_
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt q.z.1.2.2.isLt,Nat.zero_add]
  have first := Capped.totalize (equals slot.computes (const raw 0))
  have end_ : Num raw (fun q=>(decide (q.z.2.val≠0)).toNat) := by
    apply (NativeDfsLeaf.MaskFile.choose first (Capped.totalize (const raw 0)) (Capped.totalize (const raw 1))).congr
    intro q
    by_cases zero : q.z.2.val=0 <;>simp [zero]
  exact (Capped.totalize (plus (mul (const raw 2) num.computes) end_.computes)).successor
theorem marked_flag : Flag wireSite (fun z:AtWire=>z.1.hitsMarked z.2) := by
  have code := bytes.then_ (mark_file.reindex atEdge)
  have req := (copy wireSite).first.then_ (seatCode.reindex Sigma.fst)
  have eq_ := Capped.totalize (equals code.computes req.computes)
  apply (ChoiceGrid.and_ cellFlag eq_).congr
  intro z
  apply congrArg (fun b:Bool=>[b])
  simp [host_test,hitsMarked,atEdge,value,encodedSome,WireHeight.names]
theorem marked_bank : Prints raw (fun q=>List.ofFn q.hitsMarked) :=
  vector raw (fun q=>q.wireNames.n) hitsMarked wireWidth marked_flag

abbrev InClass := At (fun q:Slot=>q.wires_.n)
def classSite := indexed raw (fun q:Slot=>q.wires_.n)
def selectedEdge (z : InClass) : Edge := ⟨z.1.p,physical z.1.hostMask (Fin.cast z.1.host_count z.2)⟩
theorem select_ : Num classSite (fun z:InClass=>(selectedEdge z).2.val) :=
  MaskFiles.locate (fun z:InClass=>z.1.hostMask)
    ((copy classSite).first.then_ (wireWidth.reindex Sigma.fst))
    ((copy classSite).first.then_ (hostBank.reindex Sigma.fst)) (fun z=>Fin.cast z.1.host_count z.2) (copy classSite).second
theorem gap_flag : Flag classSite (fun z:InClass=>z.1.gapMask z.2) := by
  have qs : Prints classSite (wireFile∘selectedEdge) := (copy classSite).first.first.both select_
  have code := qs.then_ (mark_file.reindex selectedEdge)
  apply (Capped.totalize (equals code.computes (const classSite 0))).congr
  intro z
  apply congrArg (fun b:Bool=>[b])
  change decide (value (selectedEdge z)=0)=z.1.gapMask z.2
  rw [gap_test]
  apply decide_eq_decide.mpr
  change encode (wireMark _ _ _ (z.1.wireNames.name (physical z.1.hostMask (Fin.cast z.1.host_count z.2))))=0 ↔ _
  rw [←z.1.selection z.2]
  exact (encodedZero _).trans (wire_available (sideOwner z.1.p.F) (rows z.1.p) (cols z.1.p) z.1.active z.1.scarce _ _).symm
theorem gap_bank : Prints raw (fun q=>List.ofFn q.gapMask) :=
  vector raw (fun q=>q.wires_.n) gapMask classWidth gap_flag

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.hostBank
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.marked_bank
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.gap_bank
