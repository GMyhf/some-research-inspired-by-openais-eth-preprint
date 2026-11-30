import Paper7.NormalBarrierSparseWalshCICondenserModulus
import Paper7.NormalBarrierBinaryModulusArithmetic
import Paper7.NormalBarrierBinaryModulusSearch

/-! Find a genuine noncube in the constructed seed field by scanning
its binary words. Each cube test is just two modular multiplications.
The public outer modulus then has the two terms X^(3^e) and -a. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier BinaryModulus QuotientRecovery QuotientRecovery.BinaryBasis
open scoped BigOperators Polynomial

def cubeWord (g x : Row (d+1)) : Row (d+1) := (multiply g (multiply g x x).1 x).1
def words (d : ℕ) := List.ofFn (word d)
def passed (g a : Row (d+1)) := (words (d+1)).all (fun x=>decide (cubeWord g x≠a))
def selectedWord (g : Row (d+1)) := ((words (d+1)).find? (passed g)).getD (packed 0)

theorem words_cover (x : Row d) : x∈words d := by
  apply List.mem_ofFn.mpr
  obtain ⟨i,eq⟩:=word_covers d (entry x)
  refine ⟨i,eq.trans ?_⟩
  apply Vector.ext;intro j hj;exact entry_packed (entry x) ⟨j,hj⟩

theorem decoding (g : Row (d+1)) : Function.Bijective (decode g) := by
  constructor
  · intro x y eq
    have xd : entry x=entry y := (chart g).injective eq
    apply Vector.ext;intro j hj;exact congrFun xd ⟨j,hj⟩
  · intro z;obtain ⟨v,h⟩:=(chart g).surjective z
    exact ⟨packed v,(chart_packed g v).symm.trans h⟩

theorem cubes (g x : Row (d+1)) : decode g (cubeWord g x)=(decode g x)^3 := by
  rw [cubeWord,(multiply_exact ..).1,(multiply_exact ..).1];ring

theorem tested (g a : Row (d+1)) : passed g a=true ↔ ∀z:AdjoinRoot (divisor g),z^3≠decode g a := by
  simp only [passed,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro good z
    obtain ⟨x,rfl⟩:=(decoding g).surjective z
    intro eq;exact good x (words_cover x) ((decoding g).injective ((cubes g x).trans eq))
  · intro good x _ eq;exact good (decode g x) ((cubes g x).symm.trans (congrArg (decode g) eq))

theorem selected_noncube (g : Row (d+1)) [Fact (Irreducible (divisor g))]
    (third : 3∣2^(d+1)-1) : ∀z:AdjoinRoot (divisor g),z^3≠decode g (selectedWord g) := by
  letI : Fintype (AdjoinRoot (divisor g)) := Fintype.ofEquiv (X (d+1)) (chart g).toEquiv
  have card : Fintype.card (AdjoinRoot (divisor g))=2^(d+1) := (Fintype.card_congr (chart g).toEquiv).symm.trans (card_cube _)
  obtain ⟨a,good⟩:=noncube (K:=AdjoinRoot (divisor g)) (card ▸ third)
  obtain ⟨x,rfl⟩:=(decoding g).surjective a
  have witness:=(tested g x).mpr good
  apply (tested g _).mp
  unfold selectedWord
  cases eq:(words (d+1)).find? (passed g) with
  | none=>
    exact False.elim ((List.find?_eq_none.mp eq x (words_cover x)) witness)
  | some b=>exact List.find?_some eq

theorem even_third (j : ℕ) : 3∣2^(2*j)-1 := by
  induction j with
  | zero=>simp
  | succ j ih=>
    obtain ⟨t,ht⟩:=ih
    have power : 2^(2*(j+1))=2^(2*j)*4 := by rw [Nat.mul_add,pow_add];rfl
    refine ⟨4*t+1,?_⟩
    rw [power]
    have:=Nat.two_pow_pos (2*j)
    omega

theorem public_modulus (g : Row (d+1)) [Fact (Irreducible (divisor g))]
    (third : 3∣2^(d+1)-1) (e : ℕ) :
    Irreducible (Polynomial.X^(3^e)-Polynomial.C (decode g (selectedWord g))) :=
  cubic_tower e _ (selected_noncube g third)

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.public_modulus
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.selected_noncube
