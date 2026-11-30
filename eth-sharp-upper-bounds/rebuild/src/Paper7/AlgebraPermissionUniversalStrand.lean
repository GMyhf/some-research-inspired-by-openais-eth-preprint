import Paper7.FinitePrecisionExposingLabels

/-! Four-slot U5b placement for an arbitrary matching of the actual
old row ports inside the printed column bundles. Each target segment
gets exactly one real negative-unit column S, each reserved block its
own padding column T, and every vacant block keeps the source pairing. -/
namespace Paper7.PermissionUniversalStrand
open SourceSeats ExposureSeats
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {k r b:ℕ} {E A:Type} (targets:A×Bool ≃ E×Bool) (slots:E×Bool ↪ Segment k r b)
  (good:∀e,Core (cell (seat (slots e) 0)))

abbrev Units:=A⊕((E×Bool)⊕(Vacant slots×Fin 2))
abbrev Wires:=(E×Bool)⊕(Units (A:=A) slots×Bool)

def tag (q:Wires (A:=A) slots):((E×Bool)×Fin 4)⊕((Vacant slots×Fin 2)×Bool):=
  match q with
  | .inl e=>.inl (e,1)
  | .inr (.inl a,s)=>.inl (targets (a,s),0)
  | .inr (.inr (.inl e),s)=>.inl (e,if s then 3 else 2)
  | .inr (.inr (.inr q),s)=>.inr (q,s)

def restore (q:((E×Bool)×Fin 4)⊕((Vacant slots×Fin 2)×Bool)):Wires (A:=A) slots:=
  match q with
  | .inl (e,j)=>match j.val with
    | 0=>.inr (.inl (targets.symm e).1,(targets.symm e).2)
    | 1=>.inl e
    | 2=>.inr (.inr (.inl e),false)
    | _=>.inr (.inr (.inl e),true)
  | .inr (v,s)=>.inr (.inr (.inr v),s)

def classify:Wires (A:=A) slots ≃ ((E×Bool)×Fin 4)⊕((Vacant slots×Fin 2)×Bool) where
  toFun:=tag targets slots
  invFun:=restore targets slots
  left_inv q:=by rcases q with e|⟨u|v|w,s⟩;rfl;simp [tag,restore];cases s <;> rfl;rfl
  right_inv q:=by
    rcases q with ⟨e,j⟩|w
    · fin_cases j
      · change Sum.inl (targets ((targets.symm e).1,(targets.symm e).2),0)=_;rw [Prod.mk.eta,Equiv.apply_symm_apply];rfl
      all_goals rfl
    · rfl

noncomputable def positions:Wires (A:=A) slots≃Seat (k+2) r b:=
  (classify targets slots).trans ((Equiv.sumCongr (Equiv.refl _) (regular slots good)).trans
  ((Equiv.sumProdDistrib _ _ _).symm.trans ((Equiv.prodCongr (segments slots) (Equiv.refl _)).trans (splitSeat k r b))))

theorem old (q:E×Bool):positions targets slots good (.inl q)=seat (slots q) 1:=rfl
theorem bridge (u:A) (s:Bool):positions targets slots good (.inr (.inl u,s))=seat (slots (targets (u,s))) 0:=rfl
theorem pad (q:E×Bool) (s:Bool):positions targets slots good (.inr (.inr (.inl q),s))=seat (slots q) (if s then 3 else 2):=rfl
theorem empty (v:Vacant slots) (j:Fin 2) (s:Bool):positions targets slots good (.inr (.inr (.inr (v,j)),s))=
  seat (regular slots good ((v,j),s)).1.val (regular slots good ((v,j),s)).2:=rfl

variable {V:Type} (own:E×Bool→V) (l:V→Word (k+2) r) (c:E→Word (k+2) r)
  (load:∀q,cell (seat (slots q) 0)=(l (own q),c q.1))
  (bundle:∀u,c (targets (u,false)).1=c (targets (u,true)).1)

include load in
theorem old_cell (q:E×Bool):cell (positions targets slots good (.inl q))=(l (own q),c q.1):=
  (segment_cell _ (good q) 1).trans (load q)

include load bundle in
theorem col (u:Units (A:=A) slots):(cell (positions targets slots good (.inr (u,true)))).2=(cell (positions targets slots good (.inr (u,false)))).2:=by
  rcases u with u|q|⟨v,j⟩
  · rw [bridge,bridge,load,load];exact (bundle u).symm
  · exact congrArg Prod.snd ((segment_cell _ (good q) 3).trans (segment_cell _ (good q) 2).symm)
  · exact regular_column slots good v j

#print axioms positions
#print axioms old_cell
#print axioms col
end Paper7.PermissionUniversalStrand
