import Paper7.FinitePrecisionExposingLabels

/-! For each actual old physical wire reserve a whole diagonal packet.
The last seat belongs to its edge's private negative-unit column.
All other seats are filled bijectively by the two ends of ordinary
negative-unit components. A non-diagonal vacancy is paired with the
packet with opposite orientation at the first coordinate. -/
namespace Paper7.PermissionUniversalSeats
open SourceSeats ExposureSeats Finset
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E:Type} {k r b:ℕ} (γ:Word (k+2) r) (copies:E×Bool ↪ Copies b)

def page (e:E×Bool):Page (k+2) r b:=((γ,γ),copies e)
def injection:(E×Bool) ↪ Page (k+2) r b:=⟨page γ copies,fun _ _ h=>copies.injective (congrArg Prod.snd h)⟩
abbrev Vac:={p:Page (k+2) r b // p∉Set.range (page γ copies)}
noncomputable def pages:((E×Bool)⊕Vac γ copies) ≃ Page (k+2) r b:=
  (Equiv.sumCongr (Equiv.ofInjective _ (injection γ copies).injective) (Equiv.refl _)).trans (Equiv.sumCompl (·∈Set.range (page γ copies)))

def flipPage (p:Page (k+2) r b):Page (k+2) r b:=(swapZero p.1,p.2)
@[simp] theorem flip_twice (p:Page (k+2) r b):flipPage (flipPage p)=p:=by simp [flipPage]
@[simp] theorem diagonal (e:E×Bool):flipPage (page γ copies e)=page γ copies e:=by
  change (swapZero (γ,γ),copies e)=((γ,γ),copies e)
  exact Prod.ext (swap_fixed _ (fun _ _=>rfl)) rfl

def flip (p:Vac γ copies):Vac γ copies:=⟨flipPage p.val,by
  rintro ⟨e,h⟩;apply p.property;refine ⟨e,?_⟩;simpa using congrArg flipPage h⟩
@[simp] theorem flip_flip (p:Vac γ copies):flip γ copies (flip γ copies p)=p:=Subtype.ext (flip_twice p.val)

def edgeSlot (q:Bool⊕(Fin (2^(k+1)-1)×Bool)):Slot (k+2):=
  match q with
  | .inl s=>extreme _ s
  | .inr (j,s)=>⟨2*j.val+(if s then 2 else 1),by have:=j.isLt;have:=Nat.two_pow_pos (k+1);rw [pow_succ 2 (k+1)];cases s <;> simp <;> omega⟩

noncomputable def inner (k:ℕ):(Bool⊕(Fin (2^(k+1)-1)×Bool)) ≃ Slot (k+2):=Equiv.ofBijective edgeSlot (by
  apply (Fintype.bijective_iff_injective_and_card _).mpr;constructor
  · intro x y he;have h:=congrArg Fin.val he;have pp:=Nat.two_pow_pos (k+1);have pw:2^(k+2)=2^(k+1)*2:=pow_succ ..
    rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩
    · exact congrArg Sum.inl (extreme_injective (by omega) he)
    · have:=j.isLt;cases x <;> cases y <;> simp [edgeSlot,extreme] at h <;> omega
    · have:=i.isLt;cases x <;> cases y <;> simp [edgeSlot,extreme] at h <;> omega
    · cases x <;> cases y
      · change 2*i.val+1=2*j.val+1 at h
        have eq:i=j:=Fin.ext (by omega);rw [eq]
      · change 2*i.val+1=2*j.val+2 at h;omega
      · change 2*i.val+2=2*j.val+1 at h;omega
      · change 2*i.val+2=2*j.val+2 at h
        have eq:i=j:=Fin.ext (by omega);rw [eq]
  · simp [pow_succ 2 (k+1)];have:=Nat.two_pow_pos (k+1);omega)

def lowPair:Fin 2×Bool ≃ Fin 4 where
  toFun q:=if q.2 then oddOffset q.1 else evenOffset q.1
  invFun j:=(⟨j.val/2,by have:=j.isLt;omega⟩,decide (j.val%2=1))
  left_inv q:=by rcases q with ⟨j,s⟩;fin_cases j <;> cases s <;> rfl
  right_inv j:=by fin_cases j <;> rfl

def rearrange:((Vac γ copies×(Slot k×Fin 2))×Bool) ≃ Vac γ copies×(Slot k×(Fin 2×Bool)) where
  toFun q:=(if q.2 then flip γ copies q.1.1 else q.1.1,q.1.2.1,q.1.2.2,q.2)
  invFun q:=((if q.2.2.2 then flip γ copies q.1 else q.1,(q.2.1,q.2.2.1)),q.2.2.2)
  left_inv q:=by rcases q with ⟨⟨v,j,s⟩,b⟩;cases b <;> simp
  right_inv q:=by rcases q with ⟨v,j,s,b⟩;cases b <;> simp

def regular:((Vac γ copies×(Slot k×Fin 2))×Bool) ≃ Vac γ copies×Slot (k+2):=
  (rearrange γ copies).trans (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) lowPair).trans (splitPosition k)))

abbrev Units:=E⊕(((E×Bool)×Fin (2^(k+1)-1))⊕(Vac γ copies×(Slot k×Fin 2)))
abbrev Wires:=(E×Bool)⊕(Units γ copies×Bool)

def classify:Wires γ copies ≃ ((E×Bool)×(Bool⊕(Fin (2^(k+1)-1)×Bool)))⊕((Vac γ copies×(Slot k×Fin 2))×Bool) where
  toFun q:=match q with
    | .inl e=>.inl (e,.inl false)
    | .inr (.inl e,s)=>.inl ((e,s),.inl true)
    | .inr (.inr (.inl (e,j)),s)=>.inl (e,.inr (j,s))
    | .inr (.inr (.inr v),s)=>.inr (v,s)
  invFun q:=match q with
    | .inl (e,.inl false)=>.inl e
    | .inl ((e,s),.inl true)=>.inr (.inl e,s)
    | .inl (e,.inr (j,s))=>.inr (.inr (.inl (e,j)),s)
    | .inr (v,s)=>.inr (.inr (.inr v),s)
  left_inv q:=by rcases q with p|⟨p|p|p,s⟩ <;> rfl
  right_inv q:=by rcases q with ⟨⟨e,s⟩,t|j⟩|p;cases t <;> rfl;rfl;rfl

noncomputable def positions:Wires γ copies ≃ Seat (k+2) r b:=
  (classify γ copies).trans ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (inner k)) (regular γ copies)).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr (pages γ copies) (Equiv.refl _))))

theorem old (e:E×Bool):positions γ copies (.inl e)=(page γ copies e,extreme _ false):=rfl
theorem special (e:E) (s:Bool):positions γ copies (.inr (.inl e,s))=(page γ copies (e,s),extreme _ true):=rfl

theorem cell_diag (e:E×Bool) (j:Slot (k+2)):cell (page γ copies e,j)=(γ,γ):=by
  apply Prod.ext <;> funext i <;> simp [page,cell,turn]

theorem columns (u:Units γ copies):(cell (positions γ copies (.inr (u,true)))).2=(cell (positions γ copies (.inr (u,false)))).2:=by
  rcases u with e|⟨e,j⟩|⟨v,j,i⟩
  · rw [special,special,cell_diag,cell_diag]
  · change (cell (page γ copies e,edgeSlot (.inr (j,true)))).2=(cell (page γ copies e,edgeSlot (.inr (j,false)))).2
    rw [cell_diag,cell_diag]
  · exact pair_col_word (v.val,j) i

theorem pin_slot (u:Units γ copies):0<(positions γ copies (.inr (u,true))).2.val:=by
  rcases u with e|⟨e,j⟩|⟨v,j,i⟩
  · change 0<2^(k+2)-1;have:=Nat.one_lt_two_pow (by omega:k+2≠0);omega
  · change 0<2*j.val+2;omega
  · change 0<4*j.val+(2*i.val+1);omega

#print axioms positions
#print axioms columns
#print axioms pin_slot
end Paper7.PermissionUniversalSeats
