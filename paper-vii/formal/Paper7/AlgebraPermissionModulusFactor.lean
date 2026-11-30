import Paper7.AlgebraPermissionModulusWords
import Paper7.AlgebraPermissionModulusFold

/-! Detect reducibility by multiplying all positive-degree binary
factor masks. Every proper factor of the degree-e monic candidate
fits the original e-bit field. The convolution compares actual bits. -/
namespace Paper7.PermissionModulusFactor
open QuadraticVerifier NormalBarrier.BinaryModulus Polynomial QuadraticVerifier.RankReduction.Tape
  PermissionModulusWords PermissionModulusFold
open scoped Polynomial BigOperators
def digit (e a k:ℕ):Bool:=if k<e then a.testBit k else false
def productBit (e a b k:ℕ):Bool:=fold Bool.xor false (fun i=>digit e a i && digit e b (k-i)) (k+1)
def targetBit (e p k:ℕ):Bool:=if k=e then true else digit e p k
def positive (e a:ℕ):Bool:=fold (· || ·) false (fun k=>decide (0<k) && a.testBit k) e
def same (e p a b:ℕ):Bool:=fold (· && ·) true (fun k=>decide (productBit e a b k=targetBit e p k)) (2*e)
def divides (e p a b:ℕ):Bool:=positive e a && positive e b && same e p a b

theorem parity (f:ℕ→F) (n:ℕ):fold Bool.xor false (fun i=>bit (f i)) n=bit (∑i∈Finset.range n,f i):=by
  induction n with
  | zero=>simp only [fold,Finset.range_zero,Finset.sum_empty];decide
  | succ n ih=>rw [fold,ih,Finset.sum_range_succ,bit_add]
theorem mul_bit (e a b k:ℕ):productBit e a b k=bit (((plain e a)*(plain e b)).coeff k):=by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(plain e a).coeff i * (plain e b).coeff j),←parity]
  unfold productBit;congr 1;funext i;rw [bit_mul,bit_coeff,bit_coeff];rfl
theorem monic_bit (e p k:ℕ):targetBit e p k=bit ((PermissionModulusWords.monic e p).coeff k):=by
  rw [monic_eq,coeff_add,coeff_X_pow,bit_add,bit_coeff]
  unfold targetBit digit
  by_cases atE:k=e
  · subst k;simp [bit]
  · simp [atE,bit]
theorem positive_ (e a:ℕ):positive e a=true ↔ 0<(plain e a).natDegree:=by
  rw [positive,some_,has_degree];simp only [Bool.and_eq_true,decide_eq_true_eq]
theorem same_ (e p a b:ℕ) (he:0<e):same e p a b=true ↔ plain e a*plain e b=PermissionModulusWords.monic e p:=by
  rw [same,all_];simp only [decide_eq_true_eq,mul_bit,monic_bit,bit_injective.eq_iff]
  constructor
  · intro eq;ext k
    by_cases low:k<2*e
    · exact eq k low
    · have small (x:ℕ):(plain e x).natDegree<e:=by
        by_cases h:plain e x=0
        · rw [h,natDegree_zero];exact he
        · exact (natDegree_lt_iff_degree_lt h).mpr (fromFn_degree_lt _)
      rw [coeff_eq_zero_of_natDegree_lt (show (plain e a*plain e b).natDegree<k from
        natDegree_mul_le.trans_lt (by have ha:=small a;have hb:=small b;omega)),
        coeff_eq_zero_of_natDegree_lt (show (PermissionModulusWords.monic e p).natDegree<k by rw [monic_degree];omega)]
  · intro eq k _;rw [eq]

theorem criterion (e p Q:ℕ) (he:0<e) (room:2^e≤Q):Irreducible (PermissionModulusWords.monic e p) ↔
    ¬ ∃ a : ℕ, a < Q ∧ ∃ b : ℕ, b < Q ∧ divides e p a b = true:=by
  simp only [divides,Bool.and_eq_true,positive_,same_ e p _ _ he]
  let f:=PermissionModulusWords.monic e p
  have deg:f.natDegree=e:=monic_degree e p
  have nonzero:f≠0:=(monic_monic e p).ne_zero
  constructor
  · rintro irr ⟨a,_,b,_,⟨ga,gb⟩,eq⟩
    obtain unit|unit:=irr.isUnit_or_isUnit eq.symm
    · have zero:=natDegree_eq_zero_of_isUnit unit;omega
    · have zero:=natDegree_eq_zero_of_isUnit unit;omega
  · intro excluded
    refine ⟨not_isUnit_of_natDegree_pos f (deg ▸ he),?_⟩
    intro g h eq
    by_contra! deny
    have gnz:g≠0:=fun z=>nonzero (by change PermissionModulusWords.monic e p=0;rw [eq,z,zero_mul])
    have hnz:h≠0:=fun z=>nonzero (by change PermissionModulusWords.monic e p=0;rw [eq,z,mul_zero])
    have positive' (y:P) (nz:y≠0) (nu:¬IsUnit y):0<y.natDegree:=by
      by_contra! z;apply nu;rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree nz,Nat.le_zero.mp z];rfl
    have hg:=positive' g gnz deny.1;have hh:=positive' h hnz deny.2
    have sum:e=g.natDegree+h.natDegree:=by rw [←deg,show f=g*h from eq,natDegree_mul gnz hnz]
    obtain ⟨a,ha,aa⟩:=all_low e g (by omega);obtain ⟨b,hb,bb⟩:=all_low e h (by omega)
    exact excluded ⟨a,ha.trans_le room,b,hb.trans_le room,⟨aa ▸ hg,bb ▸ hh⟩,by rw [aa,bb,←eq]⟩
#print axioms mul_bit
#print axioms criterion
end Paper7.PermissionModulusFactor
