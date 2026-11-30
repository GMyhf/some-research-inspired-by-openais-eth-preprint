import Paper7.OrdinaryMenuDiagonalSeats
import Paper7.FinitePrecisionExposingWindow
/-! The column carrier permutation is the transposition of each original
equality column and its single planted signed unit, together with the
actual opposite-orientation matches on all remaining pairs. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork SubdivisionSpin MeshRatio
open scoped Classical
variable {k r b:ℕ} {E V R:Type}
  (own:E×Bool→V) (γ:SourceSeats.Word (k+2) r) (slots:E↪Segment k r b)
  (diagonal:∀e,cell (seat (slots e) 0)=(γ,γ))
def core (e:E):Core (cell (seat (slots e) 0)):=by rw [diagonal];exact fun _ _=>rfl
local notation "F" => positions slots (core γ slots diagonal)
abbrev rowWords:V⊕(Units slots×Bool)→SourceSeats.Word (k+2) r:=Sum.elim (fun _=>γ) (fun u=>(cell (F (.inr u))).1)
abbrev colWords:E⊕Units slots→SourceSeats.Word (k+2) r:=Sum.elim (fun _=>γ) (fun u=>(cell (F (.inr (u,false)))).2)
include diagonal in
theorem planted (e:E) (j:Fin 4):cell (seat (slots e) j)=(γ,γ):=(segment_cell _ (core γ slots diagonal e) _).trans (diagonal e)
theorem column (u:Units slots):(cell (F (.inr (u,true)))).2=(cell (F (.inr (u,false)))).2:=by
  rcases u with e|⟨v,j⟩
  · rw [unit_,unit_,planted γ slots diagonal,planted γ slots diagonal]
  · exact pair_col_word v.val j
variable [Fintype E] [Fintype V] [CommRing R] (T:OrdinaryMenu.Tensors own R) (pol:Units slots→Bool)
local notation "G" => network own T pol
theorem labels (z:Seat (k+2) r b):
    (rowWords (V:=V) γ slots diagonal ((G).left ((F).symm z)),colWords γ slots diagonal ((G).right ((F).symm z)))=cell z:=by
  obtain ⟨q,rfl⟩:=(F).surjective z;rw [Equiv.symm_apply_apply]
  rcases q with ⟨e,s⟩|⟨u,s⟩
  · exact (planted γ slots diagonal e _).symm
  · cases s
    · rfl
    · exact Prod.ext rfl (column γ slots diagonal u).symm
abbrev packing:=pack G (F).symm
abbrev groups (d:Fin (k+2)):=owners G (F).symm (rowWords γ slots diagonal) (colWords γ slots diagonal)
  (labels own γ slots diagonal T pol) d
def carriers:E⊕Units slots≃E⊕Units slots where
  toFun x:=match x with | .inl e=>.inr (.inl e) | .inr (.inl e)=>.inl e | .inr (.inr (v,j))=>.inr (.inr (opposite slots (core γ slots diagonal) v,j))
  invFun x:=match x with | .inl e=>.inr (.inl e) | .inr (.inl e)=>.inl e | .inr (.inr (v,j))=>.inr (.inr ((opposite slots (core γ slots diagonal)).symm v,j))
  left_inv x:=by rcases x with e|(e|⟨v,j⟩) <;>simp
  right_inv x:=by rcases x with e|(e|⟨v,j⟩) <;>simp
theorem reads (x y:Wires slots) (v:Segment k r b) (i j:Fin 4) (step:i.val=j.val+1)
    (hx:F x=seat v i) (hy:F y=seat v j):Reads (packing own γ slots diagonal T pol) (prev (k+2)) x ((G).right y):=by
  let p:Fin (pages (k+2) r b):=(page (k+2) r b).symm v.1
  refine ⟨p,pos v.2 i,pos v.2 j,?_,?_,?_⟩
  · change (F).symm (page (k+2) r b p,pos v.2 i)=x
    rw [show page (k+2) r b p=v.1 from Equiv.apply_symm_apply ..];exact (F).symm_apply_eq.mpr hx.symm
  · apply congrArg (G).right
    change (F).symm (page (k+2) r b p,pos v.2 j)=y
    rw [show page (k+2) r b p=v.1 from Equiv.apply_symm_apply ..];exact (F).symm_apply_eq.mpr hy.symm
  · rw [prev_node];change -1=((4*v.2.val+j.val:ℕ):ℤ)-((4*v.2.val+i.val:ℕ):ℤ);omega
theorem hard (e:E) (s:Bool):Reads (packing own γ slots diagonal T pol) (prev (k+2)) (.inl (e,s)) (carriers γ slots diagonal (.inl e)):=by
  cases s
  · exact reads own γ slots diagonal T pol _ (.inr (.inl e,false)) (slots e) 1 0 rfl rfl rfl
  · exact reads own γ slots diagonal T pol _ (.inr (.inl e,true)) (slots e) 3 2 rfl rfl rfl
theorem pin (u:Units slots):Reads (packing own γ slots diagonal T pol) (prev (k+2)) (.inr (u,true)) (carriers γ slots diagonal (.inr u)):=by
  rcases u with e|⟨w,j⟩
  · exact reads own γ slots diagonal T pol _ (.inl (e,false)) (slots e) 2 1 rfl rfl rfl
  · let v:=opposite slots (core γ slots diagonal) w
    exact reads own γ slots diagonal T pol _ (.inr (.inr (v,j),false)) v.val (oddOffset j) (evenOffset j) rfl rfl rfl

def plan:Plan own T pol (packing own γ slots diagonal T pol) (groups own γ slots diagonal T pol 0) (prev (k+2)) where
  core:=γ 0
  carriers:=carriers γ slots diagonal
  hardOwner _:=rfl
  hardRead:=hard own γ slots diagonal T pol
  pinRead:=pin own γ slots diagonal T pol

end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.plan
