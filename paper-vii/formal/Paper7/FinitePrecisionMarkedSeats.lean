import Paper7.FinitePrecisionMarkedGraph
import Paper7.AlgebraSeatedNetwork

/-! An actual full rectangular array, split into honest original
class seats and whole signed batches. A single placement and original
formula work simultaneously at every retained coordinate, probe and
mode. -/

namespace Paper7.MarkedSeats

open FinitePrecision NativePackets NativeNetwork ModeLabels MarkerBatch MarkerGeometry MarkerHost
open SourceSeats

variable {a r b b₀ h:ℕ} {R:Type} [CommRing R]

abbrev blocks (a r h:ℕ) := Fintype.card (Cell a r × Fin h)
noncomputable def key (a r h:ℕ) : Fin (blocks a r h) ≃ Cell a r × Fin h := (Fintype.equivFin _).symm

/-- The finite copy split records the linear public allocation of all
marked and unmarked copies of each ordered base pair. -/
noncomputable def copies (hb:b*4=b₀*4+h*Fintype.card (Batch a)) :
    Copies b ≃ Copies b₀ ⊕ (Fin h×Batch a) :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] using hb)

variable (q:Copies b ≃ Copies b₀ ⊕ (Fin h × Batch a))

noncomputable def splitSeats : Seat a r b ≃ (Seat a r b₀) ⊕ (Fin (blocks a r h) × Slot a × Batch a) where
  toFun z:= match q z.1.2 with
    | .inl c=>.inl ((z.1.1,c),z.2)
    | .inr m=>.inr ((key a r h).symm (z.1.1,m.1),z.2,m.2)
  invFun z:= match z with
    | .inl ((cell,c),x)=>((cell,q.symm (.inl c)),x)
    | .inr (k,x,v)=>(((key a r h k).1,q.symm (.inr ((key a r h k).2,v))),x)
  left_inv :=by
    rintro ⟨⟨c,u⟩,x⟩;cases e:q u with
    | inl v=>
      have back:q.symm (.inl v)=u:=by rw [←e,Equiv.symm_apply_apply]
      simp [e,back]
    | inr v=>
      have back:q.symm (.inr v)=u:=by rw [←e,Equiv.symm_apply_apply]
      simp [e,back]
  right_inv :=by
    rintro (⟨⟨c,u⟩,x⟩|⟨k,x,v⟩) <;> simp

noncomputable def portEquiv : (Fin (blocks a r h) × Slot a × Batch a) ≃ Units (blocks a r h) a × Bool :=
  Equiv.ofBijective _ port_bijective

variable (N:Net R) (base:Seat a r b₀ ≃ N.E)
  (l:N.V→SourceSeats.Word a r) (c:N.W→SourceSeats.Word a r)
  (baseCell:∀z:Seat a r b₀,(l (N.left (base z)),c (N.right (base z)))=cell z)

noncomputable def wire : Seat a r b ≃ (host N (blocks a r h) a).E :=
  (splitSeats q).trans (Equiv.sumCongr base portEquiv)

noncomputable def leftLabel : (host N (blocks a r h) a).V→SourceSeats.Word a r :=
  Sum.elim l fun v=>(turn v.1.2.1 (key a r h v.1.1).1).1

noncomputable def rightLabel : (host N (blocks a r h) a).W→SourceSeats.Word a r :=
  Sum.elim c fun v=>(turn v.2.1 (key a r h v.1).1).2

include baseCell in
theorem wire_cell (z:Seat a r b) :
    (leftLabel (h:=h) N l ((host N _ a).left (wire q N base z)),
     rightLabel (h:=h) N c ((host N _ a).right (wire q N base z)))=cell z := by
  rcases z with ⟨⟨u,w⟩,x⟩
  cases e:q w with
  | inl v=>
    change (leftLabel N l ((host N _ a).left _),rightLabel N c ((host N _ a).right _))=turn x u
    simp only [wire,Equiv.trans_apply,splitSeats,e,Equiv.coe_fn_mk]
    exact baseCell ((u,v),x)
  | inr v=>
    simp [wire,splitSeats,e,portEquiv,Equiv.ofBijective,port,leftLabel,rightLabel,host,SourceHost.disjoint,
      markedNet,signed,cell]

noncomputable def packed := pack (host N (blocks a r h) a) (wire q N base)

noncomputable def ownership (i:Fin a) : Ownership (packed q N base) i.val r :=
  owners (host N (blocks a r h) a) (wire q N base) (leftLabel N l) (rightLabel N c)
    (wire_cell q N base l c baseCell) i

noncomputable def markedPage (k:Fin (blocks a r h)) (v:Batch a) : Page a r b :=
  ((key a r h k).1,q.symm (.inr ((key a r h k).2,v)))

theorem markedPage_inj : Function.Injective (fun u:Fin (blocks a r h) × Batch a=>markedPage q u.1 u.2) := by
  intro u v eq
  have first:=congrArg (fun p:Page a r b=>p.1) eq
  have rest:=q.symm.injective (congrArg (fun p:Page a r b=>p.2) eq)
  have pair:=Sum.inr_injective rest
  exact Prod.ext ((key a r h).injective (Prod.ext first (Prod.mk.inj pair).1)) (Prod.mk.inj pair).2

noncomputable def placement (i:Fin a) : Placement (tiles (r:=r) (b:=b) i) (symbols i) (blocks a r h) where
  packet:=⟨fun u=>(page a r b).symm (markedPage q u.1 u.2),(page a r b).symm.injective.comp (markedPage_inj q)⟩
  rowFull _ _:=Function.surjective_id
  colFull _ _:=Function.surjective_id
  template k v:=if v then (key a r h k).1.1 i else (key a r h k).1.2 i
  orientation k v:=by funext d;simp [symbols,markedPage]

set_option maxHeartbeats 1200000 in
theorem graph_real (i:Fin a) : Realizes (packed q N base) (ownership q N base l c baseCell i)
    (placement q i) (printed i) := by
  intro g w v
  let p:Fin (pages a r b):=(page a r b).symm (markedPage q w.val.1 v)
  have pos: (tiles (r:=r) (b:=b) i).rowAt p ⟨g,rowIndex (placement q i) (printed i) w v⟩=w.val.2 :=
    row_slot (placement q i) (printed i) w v
  change wire q N base (page a r b p,(tiles i).rowAt p ⟨g,rowIndex (placement q i) (printed i) w v⟩)=_
  rw [pos]
  simp [p,wire,splitSeats,markedPage,portEquiv,Equiv.ofBijective]
  rfl

#print axioms wire_cell
#print axioms graph_real

end Paper7.MarkedSeats
