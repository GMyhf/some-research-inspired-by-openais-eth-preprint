import Paper7.FinitePrecisionExposingWires

/-! Certified owner words of the exposing graph, for arbitrary fixed
signs and arbitrary old tensors. Each new column has two raw ends,
whose full printed column words agree. -/

namespace Paper7.ExposureSeats

open SourceSeats ExposedOrdinary NativeNetwork
attribute [local instance] Classical.propDecidable

variable {k r b:ℕ} {E V R:Type}
variable (own:E×Bool→V) (l:V→Word (k+2) r) (c:E→Word (k+2) r)

def originalClass (e:E×Bool):Cell (k+2) r:=(l (own e),c e.1)

variable (slots:E×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass own l c e)

include classes in
theorem original_cell (e:E×Bool) :
    cell (positions slots good (.inl e))=originalClass own l c e := by
  rcases e with ⟨e,s⟩
  cases s <;> exact (segment_cell _ (good _) _).trans (classes _)

include classes in
theorem special_column (e:E) (j:Fin 3) (s:Bool) :
    (cell (positions slots good (.inr (.inl (e,j),s)))).2=c e := by
  rw [positions_special]
  exact congrArg Prod.snd ((segment_cell _ (good _) _).trans (classes _))

include classes in
theorem two_columns (u:Units slots) :
    (cell (positions slots good (.inr (u,true)))).2=(cell (positions slots good (.inr (u,false)))).2 := by
  rcases u with ⟨e,j⟩|⟨w,j⟩
  · rw [special_column own l c slots good classes,special_column own l c slots good classes]
  · exact regular_column slots good w j

noncomputable def rowWords : V⊕(Units slots×Bool)→Word (k+2) r :=
  Sum.elim l (fun u=>(cell (positions slots good (.inr u))).1)

noncomputable def colWords : E⊕Units slots→Word (k+2) r :=
  Sum.elim c (fun u=>(cell (positions slots good (.inr (u,false)))).2)

variable [Fintype E] [Fintype V] [CommRing R]
variable (T:OrdinaryMenu.Tensors own R) (pol:Units slots→Bool)

include classes in
theorem labels (z:Seat (k+2) r b) :
    (rowWords l slots good ((network own T pol).left ((positions slots good).symm z)),
     colWords c slots good ((network own T pol).right ((positions slots good).symm z)))=cell z := by
  obtain ⟨q,rfl⟩:=(positions slots good).surjective z
  rw [Equiv.symm_apply_apply]
  rcases q with p|⟨u,s⟩
  · exact (original_cell own l c slots good classes p).symm
  · cases s
    · rfl
    · exact Prod.ext rfl (two_columns own l c slots good classes u).symm

noncomputable abbrev packing := pack (network own T pol) (positions slots good).symm

noncomputable abbrev groups (d:Fin (k+2)) := owners (network own T pol) (positions slots good).symm
  (rowWords l slots good) (colWords c slots good) (labels own l c slots good classes T pol) d

#print axioms labels
#print axioms groups

end Paper7.ExposureSeats
