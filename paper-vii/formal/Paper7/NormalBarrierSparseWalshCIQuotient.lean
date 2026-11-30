import Paper7.NormalBarrierSparseWalshCIOutput
import Paper7.NormalBarrierQuotientOutput

/-! Build the minimum quotient directly from the nonzero original
frequencies. A triangular back-substitution provides representatives
for printing the truth table without enumerating the original cube. -/
namespace Paper7.NormalBarrier.SparseWalshCI.FrequencyQuotient
open QuadraticVerifier TraceSlices QuotientRecovery BinaryBasis LinearMap CircuitEncoding
open scoped BigOperators

def rowList (xs : List (X w×ℤ)) := xs.map (fun p=>packed p.1)

def section_ : (as : List (Item w))→X as.length→X w
  | [],_=>0
  | a::as,y=>
    let x:=section_ as (fun i=>y i.succ)
    let d:=y ⟨0,by simp⟩-form a.2 x
    entry (packed (x+d • unit a.1))

theorem section_exact (as : List (Item w)) (o : Ordered as) (y : X as.length) :
    matrix as (section_ as y)=y := by
  induction o with
  | nil=>funext i;exact i.elim0
  | @cons a as on_ off order_ ih=>
    let x:=section_ as (fun i=>y i.succ)
    let d:=y ⟨0,by simp⟩-form a.2 x
    let e:=unit a.1
    have value : section_ (a::as) y=x+d•e:=funext (entry_packed _)
    rw [value];funext i;refine Fin.cases ?_ (fun j=>?_) i
    · change form a.2 (x+d•e)=y ⟨0,by simp⟩
      rw [map_add,map_smul,show form a.2 e=1 from (unit_eq a.1 ▸ unit_value _ _).trans on_,smul_eq_mul,mul_one]
      dsimp [d];abel
    · change form (as.get j).2 (x+d•e)=y j.succ
      rw [map_add,map_smul,show form (as.get j).2 e=0 from (unit_eq a.1 ▸ unit_value _ _).trans (off _ (List.get_mem _ _)),smul_zero,add_zero]
      exact congrFun (ih (fun i=>y i.succ)) j

def basis_ (xs : List (X w×ℤ)) := (buildWork (rowList xs)).1

theorem ker_from_list (C : X w→Bool) (xs : List (X w×ℤ))
    (supplied : ∀u z,(u,z)∈xs ↔ walsh C u≠0 ∧ z=walsh C u) :
    ker (matrix (basis_ xs))=periods C := by
  ext x
  have ann : matrix (basis_ xs) x=0 ↔ annihilates (basis_ xs) x := by
    constructor
    · intro eq i hi;obtain ⟨j,rfl⟩:=List.get_of_mem hi;exact congrFun eq j
    · intro eq;funext i;exact eq _ (List.get_mem _ i)
  rw [mem_ker,ann,basis_,(buildWork_exact _).1,build_ann,period_coords]
  constructor
  · intro rows f hf
    let u:=(dual w).symm f
    have val : walsh C u=walshCoeff C f:=by simp [walsh,u]
    have n:walsh C u≠0 := val ▸ (Finset.mem_filter.mp hf).2
    have contain : packed u∈rowList xs:=List.mem_map.mpr ⟨(u,walsh C u),(supplied _ _).2 ⟨n,rfl⟩,rfl⟩
    have h:=rows _ contain
    change dual w u x=0 at h
    rw [show dual w u=f from (dual w).apply_symm_apply f] at h;exact h
  · intro all_ p hit
    obtain ⟨⟨u,z⟩,mem,rfl⟩:=List.mem_map.mp hit
    exact all_ (dual w u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,((supplied _ _).1 mem).1⟩)

def packedOutput (C : X w→Bool) (xs : List (X w×ℤ)) : Output w :=
  let rs:=basis_ xs
  ⟨rs.length,Vector.ofFn (fun i:Fin w=>packed (matrix rs (unit i))),
    Vector.ofFn (fun i=>C (section_ rs (numbered rs.length i)))⟩

theorem map_exact (C : X w→Bool) (xs : List (X w×ℤ)) : outputMap (packedOutput C xs)=matrix (basis_ xs) := by
  apply (Pi.basisFun F (Fin w)).ext
  intro i;funext j
  change form (packed _) (Pi.basisFun F (Fin w) i)=_
  rw [unit_value,entry_packed]
  simp [packedOutput,entry_packed,unit_eq]

theorem print_bit (C : X w→Bool) (xs : List (X w×ℤ)) (x : X w) :
    outputBit (packedOutput C xs) x=C (section_ (basis_ xs) (matrix (basis_ xs) x)) := by
  unfold outputBit
  simp only [packedOutput,Vector.getElem_ofFn]
  exact congrArg (fun y=>C (section_ (basis_ xs) y))
    (((numbered (basis_ xs).length).apply_symm_apply _).trans (DFunLike.congr_fun (map_exact C xs) x))

set_option maxHeartbeats 1000000 in
theorem recovered (c : Circuit (Fin w)) (t s : ℕ) (tp : 0<t) (sp : 0<s)
    (cap : (spectrum (predicate c)).card≤s) :
    let C:=predicate c
    let xs:=outputPairs t s c
    let out_:=packedOutput C xs
    Function.Surjective (outputMap out_) ∧ ker (outputMap out_)=periods C ∧ out_.rank=dimension C ∧
    (∀x,outputBit out_ x=C x) ∧ (buildWork (rowList xs)).2≤s*(w*(1+3*w)+w) := by
  let C:=predicate c
  let xs:=outputPairs t s c
  obtain ⟨_,len,vals⟩:=output_exact c t s tp sp cap
  let rs:=basis_ xs
  have ord : Ordered rs:=by change Ordered (buildWork (rowList xs)).1;rw [(buildWork_exact _).1];exact build_ordered _
  have onto:=matrix_onto rs ord
  have ker_:=ker_from_list C xs vals
  have rank:rs.length=dimension C := by
    have eq:=(matrix rs).finrank_range_add_finrank_ker
    have whole:=(periods C).finrank_quotient_add_finrank (R:=F)
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,ker_] at eq
    unfold dimension;omega
  refine ⟨map_exact C xs ▸ onto,map_exact C xs ▸ ker_,rank,?_,?_⟩
  · intro x
    change outputBit (packedOutput C xs) x=C x
    rw [print_bit]
    let y:=section_ rs (matrix rs x)
    have eq:matrix rs y=matrix rs x:=section_exact rs ord _
    have per:y-x∈periods C:=ker_ ▸ mem_ker.mpr ((map_sub _ ..).trans (sub_eq_zero.mpr eq))
    exact bit_eq ((quotient_kernel C y x).mpr per)
  · exact (buildWork_exact _).2.trans (Nat.mul_le_mul_right _ (by simpa [rowList,xs] using len))

end Paper7.NormalBarrier.SparseWalshCI.FrequencyQuotient
#print axioms Paper7.NormalBarrier.SparseWalshCI.FrequencyQuotient.recovered
