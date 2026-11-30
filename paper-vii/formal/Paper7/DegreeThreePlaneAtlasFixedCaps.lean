import Paper7.DegreeThreePlaneAtlasFixedSpine

/-! The bottom cap connects the last variable to the first clause. The top
cap contains the three original connector vertices and returns to the
first variable, through temporary joins only. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
open Mesh Mesh.Outer
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)
theorem bottom_cap:Reach T (seam T 0) (.right (.join 0)):=by
  have a:Reach T (seam T 0) (.lower false):=edge T (.low 0)
  have b:Reach T (.lower false) (.lower true):=edge T (.low 1)
  have c:Reach T (.lower true) (.right (.join 0)):=edge T (.low 2)
  exact join T (join T a b trivial) c trivial
theorem top_in:Reach T (.right (.join (Fin.last m))) (.upper 1):=by
  have a:Reach T (.right (.join (Fin.last m))) (.upper 0):=edge T (.high 0)
  have b:Reach T (.upper 0) (.upper 1):=edge T (.high 1)
  exact join T a b (Or.inl rfl)
theorem top_edge (i:Fin 2):Reach T (.upper ⟨i.val+1,by omega⟩) (.upper ⟨i.val+2,by omega⟩):=by
  fin_cases i
  · exact edge T (.high 2)
  · exact edge T (.high 3)
theorem top_out:Reach T (.upper 3) (seam T (Fin.last (3*m))):=by
  have a:Reach T (.upper 3) (.upper 4):=edge T (.high 4)
  have b:Reach T (.upper 4) (seam T (Fin.last (3*m))):=edge T (.high 5)
  exact join T a b (Or.inr rfl)
theorem bottom_link (live:T.Live) (v:Fin n) (lastv:v.val+1=n):Reach T (back T (bottom T live v)) (.right (.join 0)):=by
  have h:=foot T (bottom T live v)
  have z:(bottom T live v).rev.castSucc=0:=by
    apply Fin.ext;change 3*m-((bottom T live v).val+1)=0;rw [final_block T live v lastv,Nat.sub_self]
  rw [z] at h
  exact join T h (bottom_cap T) trivial
theorem top_link (live:T.Live) (v:Fin n) (firstv:v.val=0):Reach T (.upper 3) (front T (top T live v)):=by
  have h:=head_ T (top T live v)
  have z:(top T live v).rev.succ=Fin.last (3*m):=by
    apply Fin.ext;change 3*m-((top T live v).val+1)+1=3*m
    have pos:0<3*m:=Nat.zero_lt_of_lt (top T live v).isLt
    rw [first_block T live v firstv];omega
  rw [z] at h
  exact join T (top_out T) h trivial
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed.top_link

