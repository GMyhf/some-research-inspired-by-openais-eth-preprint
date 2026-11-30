import Paper7.GlobalParityBinaryTower

/-! At each deterministic stage the Artin–Schreier image is precisely
the kernel of the ordinary absolute trace. Its own kernel is the original
embedded binary field, including in the one-dimensional base. -/
namespace Paper7.GlobalParityArtinImage
open GlobalParityBinaryTower GlobalParityBinaryQuadratic
noncomputable section
variable (S:Stage d)
def map_:S.K→ₗ[F]S.K where
  toFun x:=x^2+x
  map_add' x y:=by
    calc (x+y)^2+(x+y)=(x^2+x)+(y^2+y)+(x*y+x*y):=by ring
         _=_:=by rw [S.binary,add_zero]
  map_smul' k x:=by
    rcases GlobalParityCoordinates.bit k with z|u
    · rw [z];simp
    · rw [u];simp
theorem kernel:LinearMap.ker (map_ S)=LinearMap.range (Algebra.linearMap F S.K):=by
  ext x;rw [LinearMap.mem_ker,LinearMap.mem_range]
  change x^2+x=0 ↔ ∃u:F,algebraMap F S.K u=x
  constructor
  · intro h;have split:x*(x+1)=0:=by rwa [mul_add,mul_one,←pow_two]
    rcases mul_eq_zero.mp split with z|u
    · exact ⟨0,(map_zero _).trans z.symm⟩
    · have neg:x= -1:=eq_neg_of_add_eq_zero_left u
      exact ⟨1,(map_one _).trans (neg.trans (neg_self S.binary 1)).symm⟩
  · rintro ⟨u,rfl⟩;rcases GlobalParityCoordinates.bit u with z|o
    · simp [z]
    · simp only [o,map_one,one_pow];exact S.binary 1
theorem trace_onto:Function.Surjective (Algebra.trace F S.K):=by
  intro u;rcases GlobalParityCoordinates.bit u with z|o
  · exact ⟨0,(map_zero _).trans z.symm⟩
  · exact ⟨S.pivot,S.trace_one.trans o.symm⟩
theorem range_:LinearMap.range (map_ S)=LinearMap.ker (Algebra.trace F S.K):=by
  have incl:LinearMap.range (map_ S)≤LinearMap.ker (Algebra.trace F S.K):=by rintro x ⟨y,rfl⟩;exact S.artin y
  apply Submodule.eq_of_le_of_finrank_eq incl
  have r:Module.finrank F (LinearMap.ker (map_ S))=1:=by
    rw [kernel,LinearMap.finrank_range_of_inj (show Function.Injective (Algebra.linearMap F S.K) from (algebraMap F S.K).injective),Module.finrank_self]
  have tr:Module.finrank F (LinearMap.range (Algebra.trace F S.K))=1:=by
    rw [LinearMap.range_eq_top.mpr (trace_onto S),finrank_top,Module.finrank_self]
  have u:=LinearMap.finrank_range_add_finrank_ker (map_ S)
  have v:=LinearMap.finrank_range_add_finrank_ker (Algebra.trace F S.K)
  omega
theorem criterion (x:S.K):(∃y:S.K,y^2+y=x) ↔ Algebra.trace F S.K x=0:=by
  change x∈LinearMap.range (map_ S) ↔ x∈LinearMap.ker (Algebra.trace F S.K)
  rw [range_]
#print axioms criterion
end
end Paper7.GlobalParityArtinImage
