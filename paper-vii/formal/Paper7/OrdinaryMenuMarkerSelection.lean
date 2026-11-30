import Paper7.OrdinaryMenuMarkerAddresses
/-! Re-use the same port locations after choosing one literal per marker.
Exactly the old-core rows and possible old-core shifted columns are discarded.
Both names are injected into the original set of old wires. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows
open scoped Classical
variable {R:Type} [CommRing R] {n a B d r:ℕ} {N:Net R} {bits:Fin n→Bool}
variable (F:Packing (host N bits) a B) (O:Ownership F d r) (t:FinitePrecision.Word (a+1)) (g:Fin r)
def recolor (bs:Fin n→Bool):Packing (host N bs) a B where
  P:=F.P
  M:=F.M
  rowWire:=F.rowWire
  colWire:=F.colWire
  aligns:=F.aligns
def colors (bs:Fin n→Bool):Ownership (recolor F bs) d r where
  tiles:=O.tiles
  rg:=O.rg
  cg:=O.cg
  row_in:=O.row_in
  col_in:=O.col_in
abbrev Site:=Position O.tiles g
def hardRow (i:Site F O g):Prop:=∃e:N.E,leftWire F O g i=.inl e
def hardShift (i:Site F O g):Prop:=∃e:N.E,nextWire F O t g i=some (.inl e)
def eligible (i:Site F O g):Prop:=¬hardRow F O g i ∧ ¬hardShift F O t g i
abbrev Kept:={i:Site F O g//eligible F O t g i}
theorem eligible_size:Fintype.card (Site F O g)≤Fintype.card (Kept F O t g)+2*Fintype.card N.E:=by
  classical
  let I:=Site F O g
  let old:=fun i:I=>hardRow F O g i
  let shift:=fun i:I=>hardShift F O t g i
  let holes:Finset I:=(Finset.univ.filter old)∪(Finset.univ.filter shift)
  have cover:Finset.univ⊆(Finset.univ.filter (eligible F O t g))∪holes:=by
    intro i _;by_cases a:old i
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩))
    · by_cases b:shift i
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)
  have left:Fintype.card {i:I//old i}≤Fintype.card N.E:=by
    apply Fintype.card_le_of_injective (fun i=>Classical.choose i.property)
    intro i j h;apply Subtype.ext;apply left_injective F O g
    exact (Classical.choose_spec i.property).trans ((congrArg Sum.inl h).trans (Classical.choose_spec j.property).symm)
  have right:Fintype.card {i:I//shift i}≤Fintype.card N.E:=by
    apply Fintype.card_le_of_injective (fun i=>Classical.choose i.property)
    intro i j h;apply Subtype.ext
    exact next_injective F O t g (Classical.choose_spec i.property) ((Classical.choose_spec j.property).trans (congrArg (fun e=>some (Sum.inl e)) h.symm))
  have total:=(Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have pair:holes.card≤(Finset.univ.filter old).card+(Finset.univ.filter shift).card:=Finset.card_union_le ..
  have l:(Finset.univ.filter old).card≤Fintype.card N.E:=by simpa only [Fintype.card_subtype] using left
  have u:(Finset.univ.filter shift).card≤Fintype.card N.E:=by simpa only [Fintype.card_subtype] using right
  have k:(Finset.univ.filter (eligible F O t g)).card=Fintype.card (Kept F O t g):=by simp only [Fintype.card_subtype]
  rw [Finset.card_univ,k] at total
  omega
theorem first_marker (i:Kept F O t g):∃j:Fin n,leftWire F O g i.val=.inr j:=by
  cases e:leftWire F O g i.val with
  | inl v=>exact False.elim (i.property.1 ⟨v,e⟩)
  | inr j=>exact ⟨j,rfl⟩
def first (i:Kept F O t g):Fin n:=Classical.choose (first_marker F O t g i)
theorem first_at (i:Kept F O t g):leftWire F O g i.val=.inr (first F O t g i):=Classical.choose_spec (first_marker F O t g i)
def other (i:Kept F O t g):Option (Fin n):=(nextWire F O t g i.val).bind (fun e=>e.getRight?)
theorem other_iff (i:Kept F O t g) (j:Fin n):other F O t g i=some j ↔ nextWire F O t g i.val=some (.inr j):=by
  unfold other;cases h:nextWire F O t g i.val with
  | none=>simp
  | some e=>cases e with
    | inl _=>simp
    | inr v=>change (some v:Option (Fin n))=some j ↔ some (Sum.inr v:N.E⊕Fin n)=some (.inr j);simp
theorem other_none (i:Kept F O t g) (h:other F O t g i=none):nextWire F O t g i.val=none:=by
  cases e:nextWire F O t g i.val with
  | none=>rfl
  | some z=>
    cases z with
    | inl e'=>exact False.elim (i.property.2 ⟨e',e⟩)
    | inr j=>rw [(other_iff F O t g i j).mpr e] at h;contradiction
def tests (nonzero:node (origin a) t≠0):Sheet (Kept F O t g) n where
  row i:=⟨first F O t g i,other F O t g i,fun eq_=>different F O t g nonzero i.val
    (((other_iff F O t g i _).mp eq_).trans (congrArg some (first_at F O t g i)).symm)⟩
  left:=by intro i j eq_;apply Subtype.ext;apply left_injective F O g;exact (first_at F O t g i).trans ((congrArg Sum.inr eq_).trans (first_at F O t g j).symm)
  right:=by intro i j z hi hj;apply Subtype.ext;exact next_injective F O t g ((other_iff F O t g i z).mp hi) ((other_iff F O t g j z).mp hj)
def literal (x:Tape n) (i:Fin n):Bool:=decide (x i=1)
theorem forced (nonzero:node (origin a) t≠0) (x:Tape n) (i:Kept F O t g)
    (event:((tests F O t g nonzero).row i).hit x):
    bad N (literal x) (recolor F (literal x)) (colors F O (literal x)) t g i.val:=by
  rcases event with ⟨one,zero⟩
  refine ⟨⟨first F O t g i,first_at F O t g i,decide_eq_true one⟩,?_⟩
  intro j hit
  have next_:next F O t g i.val=some j:=(next_iff F O t g i.val j).mpr hit
  have actual:nextWire F O t g i.val=some (colWire F O g i.val j):=by unfold nextWire;rw [next_];rfl
  cases h:colWire F O g i.val j with
  | inl e=>rw [h] at actual;exact False.elim (i.property.2 ⟨e,actual⟩)
  | inr u=>
    rw [h] at actual;refine ⟨u,h,?_⟩
    have z:x u=0:=zero u ((other_iff F O t g i u).mpr actual)
    simp [literal,z]
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.eligible_size
#print axioms Paper7.OrdinaryMenuMarkers.forced
