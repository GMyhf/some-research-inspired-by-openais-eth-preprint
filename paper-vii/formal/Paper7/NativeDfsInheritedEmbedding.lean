import Paper7.NativeDfsSitePadding
import Paper7.NativeDfsInheritedSpins
import Paper7.NativeDfsLeafMaskSum
/-! On every inherited incident port, embedding the physical bit view
selects the corresponding half-edge in the actual emitted child list.
The resulting word keeps the original vertex's incident-edge order. -/
noncomputable section
namespace Paper7.NativeDfsActive.Placed
open NativeNetwork NativeDfsNetwork NativeDfsNetwork.PortWords NativeDfsLeaf NativePhysicalSlots.Packing

variable (q:Group) {R:Type} (L:Left q.s R) (H:Right q.s R)
abbrev names:=edgeNumber q.s.x q.s.y L H (placement q.s.tag) (unique q.s.tag) (syms q.s q.d)
  q.r q.c (fun e=>(port_labels q.s.tag e q.d).1) (fun e=>(port_labels q.s.tag e q.d).2) q.g
abbrev view (σ:Fin q.geometry.E→Bool):=bitView (pack q.s L H) (owns q.s L H q.d) q.g (σ∘names q L H)

theorem inherited_row (σ:Fin q.geometry.E→Bool) (e:Fin q.s.E) (group_:q.r (q.s.x e)=q.g):
    rowEmbed (pack q.s L H) (owns q.s L H q.d) q.g (view q L H σ).1 e=
      σ (halfNumber q.s.x q.s.y q.r q.c q.g (.inl ⟨e,group_⟩)):=by
  let F:=pack q.s L H;let O:=owns q.s L H q.d
  obtain ⟨p,k,i,hit⟩:=row_rep F O e
  have grp:k=q.g:=(O.row_in p k i).symm.trans (hit ▸ group_)
  subst k
  have at_:=row_physical F O q.g (view q L H σ).1 p i
  rw [←hit] at at_
  apply at_.trans
  apply congrArg σ
  change halfNumber q.s.x q.s.y q.r q.c q.g (Sum.inl (rowHalf F O q.g ⟨p,i⟩))=_
  exact congrArg (fun v=>halfNumber q.s.x q.s.y q.r q.c q.g (Sum.inl v)) (Subtype.ext hit.symm)

theorem inherited_col (σ:Fin q.geometry.E→Bool) (e:Fin q.s.E) (group_:q.c (q.s.y e)=q.g):
    colEmbed (pack q.s L H) (owns q.s L H q.d) q.g (view q L H σ).2 e=
      σ (halfNumber q.s.x q.s.y q.r q.c q.g (.inr ⟨e,group_⟩)):=by
  let F:=pack q.s L H;let O:=owns q.s L H q.d
  obtain ⟨p,k,b,i,hit⟩:=col_rep F O e
  have grp:k=q.g:=(O.col_in p k b i).symm.trans (hit ▸ group_)
  subst k
  have at_:=col_physical F O q.g (view q L H σ).2 p b i
  rw [←hit] at at_
  apply at_.trans
  apply congrArg σ
  change halfNumber q.s.x q.s.y q.r q.c q.g (Sum.inr (colHalf F O q.g ⟨p,b,i⟩))=_
  exact congrArg (fun v=>halfNumber q.s.x q.s.y q.r q.c q.g (Sum.inr v)) (Subtype.ext hit.symm)

theorem row_ports (σ:Fin q.geometry.E→Bool) (v:{v:Fin q.s.V//q.r v=q.g}):
    portTable q.s.x v.val (fun e=>rowEmbed (pack q.s L H) (owns q.s L H q.d) q.g (view q L H σ).1 e.val)=
      word q.geometry.x (oldNumber q.r q.c q.g (.inl v)) σ:=by
  change _=word (leftID q.s.x q.s.y q.r q.c q.g) (oldNumber q.r q.c q.g (.inl v)) σ
  rw [row_word q.s.x q.s.y q.r q.c q.g v σ]
  apply congrArg List.ofFn
  funext i
  let e:=edgeAt q.s.x v.val i
  exact inherited_row q L H σ e.val ((congrArg q.r e.property).trans v.property)

theorem col_ports (σ:Fin q.geometry.E→Bool) (v:{v:Fin q.s.H//q.c v=q.g}):
    portTable q.s.y v.val (fun e=>colEmbed (pack q.s L H) (owns q.s L H q.d) q.g (view q L H σ).2 e.val)=
      word q.geometry.x (oldNumber q.r q.c q.g (.inr v)) σ:=by
  change _=word (leftID q.s.x q.s.y q.r q.c q.g) (oldNumber q.r q.c q.g (.inr v)) σ
  rw [col_word q.s.x q.s.y q.r q.c q.g v σ]
  apply congrArg List.ofFn
  funext i
  let e:=edgeAt q.s.y v.val i
  exact inherited_col q L H σ e.val ((congrArg q.c e.property).trans v.property)

end Paper7.NativeDfsActive.Placed
#print axioms Paper7.NativeDfsActive.Placed.row_ports
#print axioms Paper7.NativeDfsActive.Placed.col_ports
