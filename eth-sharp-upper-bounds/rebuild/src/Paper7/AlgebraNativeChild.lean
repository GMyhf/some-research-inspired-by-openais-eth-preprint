import Paper7.AlgebraNativeNetwork
import Paper7.AlgebraChildPackets

/-! Concrete child graphs retain each old endpoint once, keep the old
vertex tables literally on their ports, and attach one new independent
packet tensor per physical packet. -/

namespace Paper7.NativeNetwork

open NativePackets NativeTiles NativePacketSum Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {R K : Type} [CommRing R] [Field K] [CharZero K] {a B d r : ℕ} {N : Net R}
  (F : Packing N a B) (O : Ownership F d r)

abbrev ChildRows (g:Fin r) := (p:Fin B) × Fin (O.tiles.rows p g)
abbrev ChildCols (g:Fin r) := (p:Fin B) × (b:Fin (2^(d+1))) × Fin (O.tiles.cols p g b)
abbrev ChildEdge (g:Fin r) := ChildRows F O g ⊕ ChildCols F O g
abbrev ChildOld (g:Fin r) := {v:N.V // O.rg v=g} ⊕ {w:N.W // O.cg w=g}

def bitView (g : Fin r) : (ChildEdge F O g→Bool) ≃ Bits O.tiles g where
  toFun x := (fun p i=>x (.inl ⟨p,i⟩),fun p b j=>x (.inr ⟨p,b,j⟩))
  invFun b := Sum.elim (fun i=>b.1 i.1 i.2) (fun j=>b.2 j.1 j.2.1 j.2.2)
  left_inv x := by funext e; rcases e with ⟨p,i⟩|⟨p,b,j⟩ <;> rfl
  right_inv _ := rfl

def oldVertex (g : Fin r) : ChildEdge F O g→ChildOld F O g :=
  Sum.elim (fun i=>.inl ⟨N.left (F.rowWire ⟨i.1,O.tiles.rowAt i.1 ⟨g,i.2⟩⟩),O.row_in ..⟩)
    (fun j=>.inr ⟨N.right (F.colWire ⟨j.1,O.tiles.colAt j.1 ⟨g,j.2.1,j.2.2⟩⟩),O.col_in ..⟩)

def packetVertex (g : Fin r) : ChildEdge F O g→Fin B := Sum.elim Sigma.fst Sigma.fst

def oldTable (g : Fin r) : ChildOld F O g→(ChildEdge F O g→Bool)→R :=
  Sum.elim (fun v x=>N.lval v.val (rowEmbed F O g ((bitView F O g x).1)))
    (fun v x=>N.rval v.val (colEmbed F O g ((bitView F O g x).2)))

omit [CommRing R] in
theorem old_local (g : Fin r) (v : ChildOld F O g) (x y : ChildEdge F O g→Bool)
    (agree : ∀e,oldVertex F O g e=v → x e=y e) : oldTable F O g v x=oldTable F O g v y := by
  rcases v with v|v
  · apply N.llocal; intro e he
    obtain ⟨p,k,i,rfl⟩ := row_rep F O e
    have e : k=g := (O.row_in p k i).symm.trans ((congrArg O.rg he).trans v.property)
    subst k; rw [row_physical,row_physical]
    apply agree (.inl ⟨p,i⟩)
    exact congrArg Sum.inl (Subtype.ext he)
  · apply N.rlocal; intro e he
    obtain ⟨p,k,b,j,rfl⟩ := col_rep F O e
    have e : k=g := (O.col_in p k b j).symm.trans ((congrArg O.cg he).trans v.property)
    subst k; rw [col_physical,col_physical]
    apply agree (.inr ⟨p,b,j⟩)
    exact congrArg Sum.inr (Subtype.ext he)

def PacketLocal (g : Fin r) (T : Fin B→Bits O.tiles g→R) :=
  ∀p x y,(∀i,x.1 p i=y.1 p i) → (∀b j,x.2 p b j=y.2 p b j) → T p x=T p y

/-- Raw child construction independent of the representation of its new
packet tables, including fixed creation-time coordinate representatives. -/
noncomputable def attach (g : Fin r) (T : Fin B→Bits O.tiles g→R) (locality : PacketLocal F O g T) : Net R where
  E := ChildEdge F O g
  V := ChildOld F O g
  W := Fin B
  eFinite := inferInstance
  vFinite := inferInstance
  wFinite := inferInstance
  left := oldVertex F O g
  right := packetVertex F O g
  lval := oldTable F O g
  rval p x := T p (bitView F O g x)
  llocal := old_local F O g
  rlocal p _x _y h := locality p _ _ (fun i=>h (.inl ⟨p,i⟩) rfl) (fun b j=>h (.inr ⟨p,b,j⟩) rfl)

theorem attached_contraction (g : Fin r) (T : Fin B→Bits O.tiles g→R) (locality : PacketLocal F O g T) :
    contraction (attach F O g T locality) = ∑x:Bits O.tiles g,
      inherited O.tiles (retainedRow F O) (retainedCol F O) g x*∏p,T p x := by
  letI : DecidableEq (ChildEdge F O g) := fun _ _ => Classical.propDecidable _
  unfold contraction
  change (∑x:ChildEdge F O g→Bool,(∏v:ChildOld F O g,oldTable F O g v x)*∏p,T p (bitView F O g x))=_
  rw [←(bitView F O g).symm.sum_comp]
  apply sum_congr rfl; intro x _
  rw [Equiv.apply_symm_apply,Fintype.prod_sum_type]
  rfl

noncomputable def childNet (φ : K→+*R) (W : MatrixEntry F.P K) (β : Pick (Modes O.tiles) (wires F.P)) (g : Fin r) : Net R :=
  attach F O g (fun p x=>packet O.tiles φ W β p g x) (fun p=>packet_local O.tiles φ W β p g)

omit [CharZero K] in
theorem child_contraction (φ : K→+*R) (W : MatrixEntry F.P K) (β : Pick (Modes O.tiles) (wires F.P)) (g : Fin r) :
    contraction (childNet F O φ W β g)=
      childValue O.tiles φ W (retainedRow F O) (retainedCol F O) β g := by
  rw [childNet,attached_contraction,child_packets]

#print axioms attached_contraction
#print axioms old_local
#print axioms child_contraction

end Paper7.NativeNetwork
