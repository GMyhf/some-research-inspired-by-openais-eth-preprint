import Paper7.FinitePrecisionExposingLabels

/-! Every physical nonwrapped predecessor read, including the true
carrier permutation on all regular and special equality columns. -/

namespace Paper7.ExposureSeats

open SourceSeats ExposedOrdinary NativeNetwork SubdivisionSpin MeshRatio
attribute [local instance] Classical.propDecidable

variable {k r b:ℕ} {E V R:Type} (slots:E×Bool ↪ Segment k r b)
  (good:∀e,Core (cell (seat (slots e) 0)))

def nextSpecial : (Unit⊕Fin 3)≃(Unit⊕Fin 3) where
  toFun q:=match q with
    | .inl _=>.inr 0
    | .inr j=>match j.val with | 0=>.inr 2 | 1=>.inl () | _=>.inr 1
  invFun q:=match q with
    | .inl _=>.inr 1
    | .inr j=>match j.val with | 0=>.inl () | 1=>.inr 2 | _=>.inr 0
  left_inv q:=by rcases q with q|j;rfl;fin_cases j <;> rfl
  right_inv q:=by rcases q with q|j;rfl;fin_cases j <;> rfl

def colClass : (E⊕Units slots)≃(E×(Unit⊕Fin 3))⊕(Vacant slots×Fin 2) where
  toFun q:=match q with | .inl e=>.inl (e,.inl ()) | .inr (.inl (e,j))=>.inl (e,.inr j) | .inr (.inr u)=>.inr u
  invFun q:=match q with | .inl (e,.inl ())=>.inl e | .inl (e,.inr j)=>.inr (.inl (e,j)) | .inr u=>.inr (.inr u)
  left_inv q:=by rcases q with e|(q|q) <;> rfl
  right_inv q:=by rcases q with ⟨e,q|j⟩|q <;> rfl

noncomputable def carriers : E⊕Units slots ≃ E⊕Units slots :=
  (colClass slots).trans ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) nextSpecial)
    (Equiv.prodCongr (opposite slots good) (Equiv.refl _))).trans (colClass slots).symm)

variable [Fintype E] [Fintype V] [CommRing R] (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:Units slots→Bool)

theorem readsAt (x y:Wires slots) (w:Segment k r b) (i j:Fin 4) (hi:i.val=j.val+1)
    (hx:positions slots good x=seat w i) (hy:positions slots good y=seat w j) :
    Reads (packing own slots good T pol) (prev (k+2)) x ((network own T pol).right y) := by
  let p:Fin (pages (k+2) r b):=(page (k+2) r b).symm w.1
  refine ⟨p,pos w.2 i,pos w.2 j,?_,?_,?_⟩
  · change (positions slots good).symm (page (k+2) r b p,pos w.2 i)=x
    rw [show page (k+2) r b p=w.1 from Equiv.apply_symm_apply ..];exact (positions slots good).symm_apply_eq.mpr hx.symm
  · apply congrArg (network own T pol).right
    change (positions slots good).symm (page (k+2) r b p,pos w.2 j)=y
    rw [show page (k+2) r b p=w.1 from Equiv.apply_symm_apply ..];exact (positions slots good).symm_apply_eq.mpr hy.symm
  · rw [prev_node];change -1=((4*w.2.val+j.val:ℕ):ℤ)-((4*w.2.val+i.val:ℕ):ℤ);omega

theorem hard_reads (e:E) (s:Bool) :
    Reads (packing own slots good T pol) (prev (k+2)) (.inl (e,s)) (carriers slots good (.inl e)) := by
  cases s
  · exact readsAt slots good own T pol _ (.inr (.inl (e,0),false)) (slots (e,false)) 1 0 rfl rfl rfl
  · exact readsAt slots good own T pol _ (.inr (.inl (e,0),true)) (slots (e,true)) 3 2 rfl rfl rfl

theorem pin_reads (u:Units slots) :
    Reads (packing own slots good T pol) (prev (k+2)) (.inr (u,true)) (carriers slots good (.inr u)) := by
  rcases u with ⟨e,j⟩|⟨w,j⟩
  · fin_cases j
    · exact readsAt slots good own T pol _ (.inr (.inl (e,2),false)) (slots (e,true)) 2 1 rfl rfl rfl
    · exact readsAt slots good own T pol _ (.inl (e,false)) (slots (e,false)) 2 1 rfl rfl rfl
    · exact readsAt slots good own T pol _ (.inr (.inl (e,1),true)) (slots (e,false)) 3 2 rfl rfl rfl
  · exact readsAt slots good own T pol _ (.inr (.inr (opposite slots good w,j),false))
      (opposite slots good w).val (oddOffset j) (evenOffset j) rfl rfl rfl

variable (l:V→Word (k+2) r) (c:E→Word (k+2) r)
variable (classes:∀e,cell (seat (slots e) 0)=originalClass own l c e)
variable (g₀:Fin r) (core:∀v,l v 0=g₀)

noncomputable def plan : Plan own T pol (packing own slots good T pol)
    (groups own l c slots good classes T pol 0) (prev (k+2)) where
  core:=g₀
  carriers:=carriers slots good
  hardOwner:=core
  hardRead:=hard_reads slots good own T pol
  pinRead:=pin_reads slots good own T pol

include core in
theorem exposed_parity {n:ℕ} (two:(2:R)=0) (z:R) (g:Fin r) :
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (prev (k+2)) z
      (packing own slots good T pol) (groups own l c slots good classes T pol 0) (ZeroMode.empty _ 0 n) g)=
      if g=g₀ then contraction (SourceHost.subdivide own T) else 1 := by
  apply exposed own T pol _ _ (symbols 0) _ _ (printed 0) _ (plan slots good own T pol l c classes g₀ core)
  · exact MenuParity.entry_of_two two _ _ _
  · exact ⟨-1,by rw [prev_node];norm_num⟩

#print axioms hard_reads
#print axioms pin_reads
#print axioms exposed_parity

end Paper7.ExposureSeats
