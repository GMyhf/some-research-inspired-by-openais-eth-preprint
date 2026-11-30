import Paper7.NormalBarrierCutCoordinates
import Paper7.NormalBarrierUpdateProtocol

/-! The rank-r coordinate box is the actual dyadically scaled integer
bit of the cross part. Repetition of its rows and columns has zero
effect on the least factorization width. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped Matrix BigOperators
open DNNF Crossing Fourier QuadraticVerifier Filtered
variable {I:Type*} [Fintype I] [DecidableEq I]

def canon (x:F) : ℤ := if x=0 then 0 else 1
def support (x:Cube I) := Finset.univ.filter (fun i => x i≠0)
def index (x:Cube I) : Dim I := order I (support x)

theorem index_onto : Function.Surjective (index (I := I)) := by
  intro i
  let s := subset i
  refine ⟨fun j => if j∈s then 1 else 0,?_⟩
  have hit : support (fun j => if j∈s then 1 else 0)=s := by ext j; by_cases h:j∈s <;> simp [support,h]
  change order I _=i
  rw [hit]; exact (order I).apply_symm_apply _

theorem support_dot (x y:Cube I) : ((support x∩support y).card:F)=Fourier.dot x y := by
  have filter : support x∩support y=Finset.univ.filter (fun i => x i≠0 ∧ y i≠0) := by ext i; simp [support]
  have prod (a b:F) : (if a≠0 ∧ b≠0 then (1:F) else 0)=a*b := by decide +revert
  rw [filter,Finset.card_filter,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,prod,Fourier.dot]

def scaled (p g:ℕ) (x:F) : ZMod (2^(p+g)) := (2:ZMod (2^(p+g)))^g*(canon x:ℤ)

theorem scaled_dot (p g:ℕ) (x y:Cube I) :
    scaled p g (Fourier.dot x y)=table p g (index x) (index y) := by
  rw [←support_dot x y]
  simp only [scaled,canon,ZMod.natCast_eq_zero_iff_even,table,Matrix.of_apply,scalar,subset,
    index,Equiv.symm_apply_apply,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem factor_pull {R X Y A B:Type*} [CommRing R] {M:Matrix A B R} {w:ℕ} (h:Factors M w)
    (a:X→A) (b:Y→B) : Factors (M.submatrix a b) w := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨fun i => u (a i),fun j k => v j (b k),by ext i k; rw [e]; rfl⟩

theorem factor_surjective {R X Y A B:Type*} [CommRing R] (M:Matrix A B R) (a:X→A) (b:Y→B)
    (ha:Function.Surjective a) (hb:Function.Surjective b) (w:ℕ) :
    Factors (M.submatrix a b) w ↔ Factors M w := by
  constructor
  · intro f
    have ret := factor_pull f (Function.surjInv ha) (Function.surjInv hb)
    simpa [Matrix.submatrix_submatrix,Function.comp_def,Function.surjInv_eq] using ret
  · exact fun f => factor_pull f a b

variable {A B:Type*} [Fintype A] [Fintype B]

def crossTable (M:Cube A→ₗ[F]Cube B) (p g:ℕ) : Matrix (Cube A) (Cube B) (ZMod (2^(p+g))) :=
  Matrix.of fun x y => scaled p g (Fourier.dot y (M x))

theorem cross_least (M:Cube A→ₗ[F]Cube B) (p g:ℕ) (hp:0<p) :
    IsLeast {w | Factors (crossTable M p g) w} (budget (rank M) p) := by
  let row (x:Cube A) := index (rowCode M x)
  let col (y:Cube B) := index (colCode M y)
  have re : crossTable M p g=(table (I := Fin (rank M)) p g).submatrix row col := by
    ext i k
    exact (congrArg (scaled p g) (dot_coordinates M i k)).trans (scaled_dot p g _ _)
  rw [re]
  have equiv := factor_surjective (table (I := Fin (rank M)) p g) row col
    (index_onto.comp (row_onto M)) (index_onto.comp (col_onto M))
  have h := least_binomial (I := Fin (rank M)) p g hp
  rw [Fintype.card_fin] at h
  exact ⟨(equiv _).mpr h.1,fun w f => h.2 ((equiv w).mp f)⟩

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.cross_least
