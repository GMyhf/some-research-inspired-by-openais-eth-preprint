import Paper7.FinitePrecisionExposedReturns
import Mathlib.Data.ZMod.Basic

/-! Support is taken pointwise in each physical assignment, after
mapping the actual working-ring entries to F₂. The zero-mode packet
fixes every row, including unmatched rows, to its unique routed value. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open FinitePrecision NativeNetwork NativeTiles NativePackets NativeCauchy ModeLabels SelectedRows SelectedPacket
  NativePacketSum MenuRows ZeroMode SubdivisionSpin Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def graphFiber {A B:Type} (f:B→A) (P:A×B→Prop) (Q:B→Prop)
    (eq:∀a b,P (a,b)↔a=f b∧Q b) : {x // P x} ≃ {b // Q b} where
  toFun x := ⟨x.val.2,((eq _ _).mp x.property).2⟩
  invFun b := ⟨(f b.val,b.val),(eq _ _).mpr ⟨rfl,b.property⟩⟩
  left_inv x := Subtype.ext (Prod.ext ((eq _ _).mp x.property).1.symm rfl)
  right_inv _ := rfl

variable {R:Type} [CommRing R]

def term (N:Net R) (x:N.E→Bool) : R := (∏v,N.lval v x)*∏w,N.rval w x

abbrev surviving (ψ:R→+*ZMod 2) (N:Net R) := {x:N.E→Bool // ψ (term N x)≠0}

theorem live_iff (ψ:R→+*ZMod 2) (N:Net R) (x:N.E→Bool) :
    ψ (term N x)≠0 ↔ (∀v,ψ (N.lval v x)≠0) ∧ ∀w,ψ (N.rval w x)≠0 := by
  simp [term,map_prod,Finset.prod_ne_zero_iff]

variable {a B d r n:ℕ} {G:Layout a B} (L:TileMap G d r) (s:Symbols B r) (small:d<a)
    (t:Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*ZMod 2) (lab:Printed L s)

include φ lab in
theorem packet_eq (g:Fin r) (y:RowBits L g) (x:ColBits L g) :
    ψ (∏p,entry L s small t z (empty s d n) p g (packetBits L g (y,x) p))=
      if y=route L t g x then 1 else 0 := by
  classical
  have k (p:Fin B) (i:Fin (L.rows p g)) : ψ (localVal L s t z p g i (fun j=>x p j.1 j.2))=bitR (ZMod 2) (route L t g x p i) :=
    (map_localVal L s t z φ ψ ..).trans (physical_read L s t (ψ z) (by decide) lab ..)
  have factor (p:Fin B) (i:Fin (L.rows p g)) :
      ψ (if y p i then localVal L s t z p g i (fun j=>x p j.1 j.2) else 1-localVal L s t z p g i (fun j=>x p j.1 j.2))=
        if y p i=route L t g x p i then 1 else 0 := by
    cases hy:y p i <;> cases hx:route L t g x p i <;> simp [k,hx,bitR]
  rw [map_prod]
  simp_rw [zero_packet,map_prod]
  change (∏p,∏i,ψ (if y p i then localVal L s t z p g i (fun j=>x p j.1 j.2)
    else 1-localVal L s t z p g i (fun j=>x p j.1 j.2)))=_
  simp only [factor]
  by_cases h:y=route L t g x
  · subst y; simp
  · rw [if_neg h]
    obtain ⟨p,i,diff⟩ : ∃p i,y p i≠route L t g x p i := by
      by_contra! yes; exact h (funext (fun p=>funext (yes p)))
    exact prod_eq_zero (mem_univ p) (prod_eq_zero (mem_univ i) (if_neg diff))

variable {N:Net R} (F:Packing N a B) (O:Ownership F d r)

abbrev child (g:Fin r) := SelectedRecurrence.childNet s small t z F O (empty s d n) g

def colCondition (g:Fin r) (x:ColBits O.tiles g) :=
  ψ (retainedRow F O g (route O.tiles t g x)*retainedCol F O g x)≠0

def routed (printed:Printed O.tiles s) (g:Fin r) : surviving ψ (child (n:=n) s small t z F O g) ≃
    {x:ColBits O.tiles g // colCondition t ψ F O g x} := by
  let view := bitView F O g
  let P (b:Bits O.tiles g) := ψ (term (child (n:=n) s small t z F O g) (view.symm b))≠0
  let e : surviving ψ (child (n:=n) s small t z F O g) ≃ {b // P b} :=
    Equiv.subtypeEquiv view (fun x => by change _ ↔ ψ (term (child (n:=n) s small t z F O g) (view.symm (view x)))≠0; rw [Equiv.symm_apply_apply])
  apply e.trans (graphFiber (route O.tiles t g) P _ _)
  intro y x
  have point : term (child (n:=n) s small t z F O g) (view.symm (y,x))=
      (retainedRow F O g y*retainedCol F O g x)*∏p,entry O.tiles s small t z (empty s d n) p g (packetBits O.tiles g (y,x) p) := by
    change (∏v:ChildOld F O g,oldTable F O g v (view.symm (y,x)))*
      (∏p,entry O.tiles s small t z (empty s d n) p g (packetBits O.tiles g (view (view.symm (y,x))) p))=_
    rw [Equiv.apply_symm_apply,Fintype.prod_sum_type]
    rfl
  simp only [P,point,map_mul,packet_eq O.tiles s small t z φ ψ printed]
  by_cases h:y=route O.tiles t g x
  · subst y; simp [colCondition]
  · simp [h]

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.routed
