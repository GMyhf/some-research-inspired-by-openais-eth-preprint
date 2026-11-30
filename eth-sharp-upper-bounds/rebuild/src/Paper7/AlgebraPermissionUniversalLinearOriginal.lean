import Paper7.AlgebraPermissionUniversalLinearChild

/-! Actual original Boolean model count in the single fixed-minus-one
word, with the linear physical-edge bound and the same source logarithm. -/
namespace Paper7.PermissionUniversalLinearOriginal
open DefinitionalCNF CNFCloning PermissionUniversalAugmentedSize PermissionUniversalLinearRanges
  PermissionUniversalLinearGeometry PermissionUniversalLinearChild
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G" => encode F
local notation "n" => Fintype.card V

theorem many:n≤old G:=by
  have inj:Function.Injective (root F):=fun _ _ eq=>congrArg Sigma.fst eq
  exact (Fintype.card_le_of_injective _ inj).trans (Fintype.card_le_of_surjective _ (PermissionUniversalSize.positive_occ F))

theorem small (v:Clone F):Fintype.card (Fiber G v)≤3:=by
  rw [NormalBarrier.CircuitOrdinary.occurrences_card];exact occurrence_three F v

noncomputable def geometry (three:∀C∈F,C.length≤3):Geometry G n:=
  Classical.choice (PermissionUniversalLinearGeometry.nonempty G n (small F) (encode_width F three) (many F))

variable (three:∀C∈F,C.length≤3)
local notation "geo" => geometry F three
local notation "p₀" => precision G n

theorem recovered (rank p H dt:ℕ):
    let w:=p₀ p H dt
    PermissionUniversalPathRead.read w (length_ n) (k0 G n) (b3 G n geo w) (b5 G n geo)
      (b19 G n) (old G) (word G n geo w rank)=Fintype.card {x:V→Bool // Holds F x}:=by
  exact recovers G n geo _ rank _ (many F) (PermissionUniversalSize.positive_occ F)
    (Fintype.card_congr (solutionEquiv F)) (PermissionUniversalFormula.limit F) (active G n p H dt)

omit [DecidableEq V] in
theorem occurrences (threeF:∀C∈F,C.length≤3):old F≤3*s0 F:=by
  have all:∀j:Fin F.length,F[j].length≤3:=fun j=>threeF _ (List.getElem_mem ..)
  have z:old F≤∑_j:Fin F.length,3:=by
    dsimp only [old,Position]
    rw [Fintype.card_sigma];apply Finset.sum_le_sum;intro j _;rw [Fintype.card_fin];exact all j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at z
  dsimp only [s0];omega

theorem linear_factor (s h v:ℕ) (occ:h≤3*s):s+13*(h*v)+15*h+2≤46*(s+h*v+2):=by omega

theorem scale (B s h v:ℕ) (occ:h≤3*s):B*(s+13*(h*v)+15*h+2)≤46*B*(s+h*v+2):=by
  calc _≤B*(46*(s+h*v+2)):=Nat.mul_le_mul_left B (linear_factor s h v occ)
       _=46*B*(s+h*v+2):=by ac_rfl

theorem linear (threeF:∀C∈F,C.length≤3):
    Nat.clog 2 (m G n+s1 G n-m1 G n)=lm G n ∧
    Fintype.card (SourceSeats.Seat (k G n+2) 64 (b G n))≤
      46*(3*(2^131072+2*PermissionUniversalLinearSize.constant))*(s0 G+old G*n+2):=by
  have price:=ranges G n (many F)
  refine ⟨price.2.2.2.1,?_⟩
  rw [PermissionUniversalLinearGeometry.size]
  apply price.2.2.2.2.trans
  have occ:=occurrences G (encode_width F threeF)
  exact scale _ (s0 G) (old G) (Fintype.card V) occ

#print axioms many
#print axioms recovered
#print axioms linear
end Paper7.PermissionUniversalLinearOriginal
