import Paper7.AlgebraSeatedClauses
import Paper7.AlgebraBoundaryCount
import Paper7.FinitePrecisionMenuPowers
import Paper7.FinitePrecisionSelectedRecurrence

/-! The actual shifted local row of every selected packet has no
column at its demanded displacement. An ordinary nonzero assignment
of old rows forces its physical positive literal to one. -/

namespace Paper7.SourceSeats

open NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket NativeCauchy Finset
open scoped BigOperators

variable {a r b B n d:ℕ} {R:Type} [CommRing R]

def side (t:FinitePrecision.Word (a+1)) := decide (0<node (origin a) t)

theorem active_nz {t:FinitePrecision.Word (a+1)} (h:Active d t) : node (origin a) t≠0 := by
  obtain ⟨k,hh⟩:=h
  rw [hh]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)

theorem no_match (t:FinitePrecision.Word (a+1)) (ne:node (origin a) t≠0) (y:Slot a) :
    node (origin a) t≠(y.val:ℤ)-(extreme a (side t)).val := by
  by_cases pos:0<node (origin a) t
  · have hh : (extreme a (side t)).val=2^a-1 :=by simp [side,extreme,pos]
    rw [hh]
    have hy:=y.isLt;have:=Nat.two_pow_pos a
    omega
  · have hh : (extreme a (side t)).val=0:=by simp [side,extreme,pos]
    rw [hh]
    omega

theorem positive_spin {N:Net R} (F:Packing N a B) (O:Ownership F d r)
    (g:Fin r) (X:Bits O.tiles g) (p:Fin B) (i:Fin (O.tiles.rows p g))
    (pos:Positive N (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩))
    (nonzero:inherited O.tiles (retainedRow F O) (retainedCol F O) g X≠0) : X.1 p i=true := by
  have nr:retainedRow F O g X.1≠0:=left_ne_zero_of_mul nonzero
  cases h:X.1 p i with
  | true => rfl
  | false =>
    exfalso;apply nr
    let w:=F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩
    let v:{v:N.V // O.rg v=g}:=⟨N.left w,O.row_in p g i⟩
    apply prod_eq_zero (mem_univ v)
    change N.lval (N.left w) (rowEmbed F O g X.1)=0
    rw [pos,row_physical,h]
    rfl

variable (N:Net R) (E:Seat a r b ≃ N.E)
variable (l:N.V→Word a r) (c:N.W→Word a r)
variable (lab:∀z:Seat a r b,(l (N.left (E z)),c (N.right (E z)))=cell z)
variable (force:∀q:Cell a r,∀j:Fin b,∀h:Bool,Positive N (E ((q,(j,0)),extreme a h)))

include force in
theorem boundary_count (d:Fin a) (t:FinitePrecision.Word (a+1)) (ht:Active d.val t) (g:Fin r)
    (X:Bits (tiles (b:=b) d) g)
    (nonzero:inherited (tiles d) (retainedRow (pack N E) (owners N E l c lab d))
      (retainedCol (pack N E) (owners N E l c lab d)) g X≠0) :
    r^(a-1)*r^a*b≤MenuRows.total (tiles d) t g X := by
  let h:=side t
  let x:=extreme a h
  let ei:Seeds d r b↪Fin (pages a r b):=⟨fun u=>(page a r b).symm (edgePage d g x u),
    (page a r b).symm.injective.comp (edge_injective d g x)⟩
  rw [←seeds_size d]
  apply count_sum ei
  intro u
  let p:=ei u
  have pg:page a r b p=edgePage d g x u:=(page a r b).apply_symm_apply _
  obtain ⟨⟨v,i⟩,hi⟩:∃q,(tiles (b:=b) (r:=r) d).rowAt p q=x := (tiles d).rowAt p |>.surjective x
  have member:rowGroup d p x=g:=by change (cell (page a r b p,x)).1 d=g;rw [pg];exact edge_member .. 
  have hv:v=g:= (row_group d p v i).symm.trans ((congrArg (rowGroup d p) hi).trans member)
  subst v
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i))
  have pos:Positive N ((pack N E).rowWire ⟨p,(tiles d).rowAt p ⟨g,i⟩⟩) := by
    change Positive N (E (page a r b p,(tiles d).rowAt p ⟨g,i⟩))
    rw [pg,hi];exact force _ _ _
  have spin:=positive_spin (pack N E) (owners N E l c lab d) g X p i pos nonzero
  have missing (j:Cols (tiles (b:=b) (r:=r) d) p g) : ¬MenuRows.Hit (tiles d) t p g i j := by
    change node (origin a) t≠((_ : Slot a).val:ℤ)-((tiles d).rowAt p ⟨g,i⟩).val
    rw [hi];exact no_match t (active_nz ht) _
  have absent:=MenuRows.shifted_missing (tiles d) t p g i (packetBits (tiles d) g X p).2 missing
  change 1≤MenuRows.mistake (tiles d) t p g (packetBits (tiles d) g X p) i
  rw [MenuRows.mistake,absent]
  change 1≤(if X.1 p i=false then 0 else 1)
  rw [spin];decide

include force in
theorem each_child (φ:TruncatedProbeMenu.Base→+*R) (d:Fin a) (t:FinitePrecision.Word (a+1))
    (ht:Active d.val t) (z:R) (β:Address (symbols (r:=r) (b:=b) d) d.val n) (g:Fin r) :
    (2:R)^(r^(a-1)*r^a*b)∣contraction (SelectedRecurrence.childNet (symbols d) d.isLt t z
      (pack N E) (owners N E l c lab d) β g) := by
  rw [SelectedRecurrence.child_value]
  exact MenuRows.group_power (tiles d) (symbols d) d.isLt t z φ (printed d) ht _ β g _ (boundary_count N E l c lab force d t ht g)

#print axioms no_match
#print axioms positive_spin
#print axioms boundary_count
#print axioms each_child

end Paper7.SourceSeats
