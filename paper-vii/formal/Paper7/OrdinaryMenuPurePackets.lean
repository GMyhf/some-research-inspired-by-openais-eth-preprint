import Paper7.OrdinaryMenuMarkerSelection
import Paper7.FinitePrecisionMarkerGeometry
/-! On a real matched slot the row word and the column word read complementary
packet symbols. A doubly monochromatic wire therefore identifies an entirely
monochromatic packet, even when some physical positions are absent. -/
noncomputable section
namespace Paper7.OrdinaryMenuPure
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels OrdinaryMenuMarkers
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {n a B d r:ℕ} {N:Net R} {bits:Fin n→Bool}
variable (F:Packing (host N bits) a B) (O:Ownership F d r) (s:Symbols B r) (lab:Printed O.tiles s)
abbrev wire (p:Fin B) (i:Fin (F.P.rows p)):=(F.rowWire ⟨p,i⟩)
abbrev groupR (e:(host N bits).E):=O.rg ((host N bits).left e)
abbrev groupC (e:(host N bits).E):=O.cg ((host N bits).right e)
include lab in
theorem row_ (p:Fin B) (i:Fin (F.P.rows p)):
    groupR F O (wire F p i)=s p (!(digit d (F.P.rowSlot p i).val)):=by
  obtain ⟨⟨u,j⟩,rfl⟩:=(O.tiles.rowAt p).surjective i
  exact (O.row_in p u j).trans (lab.row p u j)
include lab in
theorem col_ (p:Fin B) (i:Fin (F.P.rows p)):
    groupC F O (wire F p i)=s p (digit d (F.P.rowSlot p i).val):=by
  let col:=F.M.mate p i
  obtain ⟨⟨g,t,j⟩,at_⟩:=(O.tiles.colAt p).surjective col
  have match_:F.colWire ⟨p,O.tiles.colAt p ⟨g,t,j⟩⟩=wire F p i:=at_ ▸ F.aligns p i
  have place:(F.P.rowSlot p i).val=t.val+2^(d+1)*(O.tiles.indices p g t j):=by
    rw [←F.M.identifies];change (F.P.colSlot p col).val=_;rw [←at_];exact O.tiles.physical ..
  rw [←match_,groupC,O.col_in,lab.col p g t j];unfold src;apply congrArg (s p)
  simp [place,digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
def Pure (s:Symbols B r) (g:Fin r) (p:Fin B):Prop:=∀b,s p b=g
include lab in
theorem pure_of_matched (p:Fin B) (i:Fin (F.P.rows p)) {g:Fin r}
    (equal:groupR F O (wire F p i)=g ∧ groupC F O (wire F p i)=g):Pure s g p:=by
  rw [row_ F O s lab,col_ F O s lab] at equal
  intro b;cases h:digit d (F.P.rowSlot p i).val <;>cases b <;>simp_all
def packOf (e:(host N bits).E):Fin B:=(F.rowWire.symm e).1
def occupied (g:Fin r) (p:Fin B):Prop:=Pure s g p ∧ Nonempty (Fin (F.P.rows p))
def present (g:Fin r):Finset (Fin B):=Finset.univ.filter (occupied F s g)
abbrev both (g:Fin r):={e:(host N bits).E//groupR F O e=g ∧ groupC F O e=g}
include lab in
theorem occupancy (g:Fin r):Fintype.card (both F O g)≤(present F s g).card*2^a:=by
  have in_ (e:both F O g):packOf F e.val∈present F s g:=by
    obtain ⟨⟨p,i⟩,h⟩:=F.rowWire.surjective e.val
    have hc:=e.property;rw [←h] at hc
    change (F.rowWire.symm e.val).1∈_;rw [←h,Equiv.symm_apply_apply]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pure_of_matched F O s lab p i hc,⟨i⟩⟩
  let key (e:both F O g):↥(present F s g)×Fin (2^a):=
    (⟨packOf F e.val,in_ e⟩,F.P.rowSlot _ (F.rowWire.symm e.val).2)
  have inject:Function.Injective key:=by
    intro x y he;apply Subtype.ext;apply F.rowWire.symm.injective
    have pc:=congrArg (fun z:↥(present F s g)×Fin (2^a)=>z.1.val) he
    have slot:=congrArg (fun z:↥(present F s g)×Fin (2^a)=>z.2) he
    change F.P.rowSlot _ (F.rowWire.symm x.val).2=F.P.rowSlot _ (F.rowWire.symm y.val).2 at slot
    change (F.rowWire.symm x.val).1=(F.rowWire.symm y.val).1 at pc
    generalize eqX:F.rowWire.symm x.val=xx at pc slot ⊢
    generalize eqY:F.rowWire.symm y.val=yy at pc slot ⊢
    rcases xx with ⟨px,ix⟩;rcases yy with ⟨py,iy⟩;change px=py at pc;subst py
    apply congrArg (Sigma.mk px);apply F.P.row_inj px;exact slot
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective key inject

def hard (p:Fin B):Prop:=∃e:N.E,packOf F (.inl e)=p
def clean (g:Fin r):Finset (Fin B):=(present F s g).filter (fun p=>¬hard F p)
theorem removed (g:Fin r):(present F s g).card≤(clean F s g).card+Fintype.card N.E:=by
  classical
  have cover:present F s g⊆clean F s g∪Finset.univ.image (fun e:N.E=>packOf F (.inl e)):=by
    intro p hp;by_cases h:hard F p
    · rcases h with ⟨e,rfl⟩;exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left
    (Finset.card_image_le.trans (Finset.card_univ (α:=N.E)).le) _))
end Paper7.OrdinaryMenuPure
#print axioms Paper7.OrdinaryMenuPure.occupancy
#print axioms Paper7.OrdinaryMenuPure.removed
