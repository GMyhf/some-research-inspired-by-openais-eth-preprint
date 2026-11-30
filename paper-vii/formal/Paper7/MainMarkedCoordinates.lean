import Paper7.MainMarkedVisits

/-! The scalar inserted on each accepted second-pass row is precisely the
factor multiplying its original unmarked jet. Restore the existing coordinates
after the scale, including arbitrary fan-out at acquisition and readout. -/
namespace Paper7.MainMarkedReuse
open TreeDescent MainScan MainMeasurements MainGroups MainReconstruction Polynomial
open scoped BigOperators Polynomial Classical

variable {A R V F T H : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra ℚ R]
variable [Fintype V] [DecidableEq V] [Fintype F] [Fintype T] {I : F→Type}

noncomputable def weight (M : Finset V) (w : V→Bool→A) (i : V) (b : Bool) : R :=
  if i∈M then algebraMap A R (w i b) else 1

omit [Algebra ℚ R] [Fintype V] [Fintype F] in
theorem local_weight (L : Layout V F) (M : Finset V) (w : V→Bool→A) (g : Fin L.ng) (u : Finset (Fin (L.size g))) :
    (∏ i,weight (R:=R) M w (L.coords ⟨g,i⟩) (decide (i∈u)))=
      algebraMap A R (∏ i : ↥(owned L M g),w (L.coords ⟨g,i.val⟩) (decide (i.val∈u))) := by
  rw [Finset.prod_coe_sort (owned L M g) (fun i => w (L.coords ⟨g,i⟩) (decide (i∈u))),map_prod]
  simp [weight,owned,Finset.prod_filter]

theorem group_scale (L : Layout V F) (M : Finset V) (w : V→Bool→A) (J : ℕ)
    (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ) (φ : (f:F)→MvPolynomial (I f) R) (D : Finset V)
    (g : Fin L.ng) (z : layoutBits L) {a : ℕ} (basis : Module.Basis (Fin a) A R) (k : Fin a) (j : Fin J) :
    basis.repr (readJet J j (jetGroup L J row t φ (weight M w) D g z)) k=
      (∏ i : ↥(owned L M g),w (L.coords ⟨g,i.val⟩) (decide (i.val∈z g)))*
      basis.repr (readJet J j (jetGroup L J row t φ (fun _ _ => 1) D g z)) k := by
  simp only [jetGroup_eq,read_take,groupValue,coeff_C_mul,local_weight,Finset.prod_const_one,one_mul,
    ←Algebra.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul]

variable (L : T→Layout V F) (q : ℕ)

omit [Fintype F] [Fintype T] in
theorem active (v : All L q) :
    ∀g,(first (L v.1).order (measure (L v.1).C (L v.1).D (L v.1).norm) v.2.2.2.1 g).1.isSome := by
  have h := v.2.2.2.2.2.property
  by_contra failed
  simp [eligible,failed] at h

noncomputable def input (v : All L q) : layoutBits (L v.1) :=
  Function.update (fun g => (first (L v.1).order (measure (L v.1).C (L v.1).D (L v.1).norm)
    v.2.2.2.1 g).1.get (active L q v g)) v.2.2.2.2.1 v.2.2.2.2.2.val

noncomputable def slot {a : ℕ} (basis : Module.Basis (Fin a) A R) (row : (Σ f,I f)→V→ℚ[X])
    (points : T→ℚ) (φ : (f:F)→MvPolynomial (I f) R) (weight_ : V→Bool→R)
    (v : All L q) (j : Fin (a*(q+1))) : A :=
  let c := finProdFinEquiv.symm j
  basis.repr (readJet (q+1) c.2 (jetGroup (L v.1) (q+1) row (points v.1) φ weight_
    (v.2.1.val \ v.2.2.1.val) v.2.2.2.2.1 (input L q v))) c.1

theorem original_coordinates {a : ℕ} (basis : Module.Basis (Fin a) A R) (row : (Σ f,I f)→V→ℚ[X])
    (points : T→ℚ) (φ : (f:F)→MvPolynomial (I f) R) (M : Finset V) (pin : V→Bool→Wire ℚ H)
    (get : Circuit ℚ H (All L q×Fin (a*(q+1)))) (map_ : ℚ→+*A) (x : H→A)
    (acquires : ∀ v j,get.evalMap map_ x (v,j)=slot L q basis row points φ (fun _ _ => 1) v j)
    (v : All L q) (j : Fin (a*(q+1))) :
    (insert (a*(q+1)) get (wire L q M pin)).evalMap map_ x (v,j)=
      slot L q basis row points φ (weight M (fun i b => (pin i b).evalMap map_ x)) v j := by
  rw [insert_value,acquires,slot,slot,group_scale]
  apply congrArg (fun x => x*_)
  apply Finset.prod_congr rfl
  intro i _
  simp only [wire,input,Function.update_self]

end Paper7.MainMarkedReuse
#print axioms Paper7.MainMarkedReuse.group_scale
#print axioms Paper7.MainMarkedReuse.original_coordinates
