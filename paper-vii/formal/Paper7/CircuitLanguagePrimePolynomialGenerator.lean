import Paper7.CircuitLanguagePrimePolynomialQuota

/-! For polynomially sparse slices, the actual original-input stream
contains polynomially many queries and its full physical preparation
has one fixed polynomial cost for each padding exponent. -/
namespace Paper7.CircuitLanguages.Preparation.PolynomialPrimes
open Relativized Counter ReductionLanguages PrimeStream

def generator (c e k : ℕ):=((readRoot k).thenDo (.arith (setQuota c e))).thenDo sweep
def schedule (c e k : ℕ) (x : Input):=words x (Fields.root k x.1) (quota_ c e x.1)
def rawCost (c e k n : ℕ):=rootFee n k+1+price c e n+1+fee n (Fields.root k n) (quota_ c e n)
def charged_ (c e k n : ℕ):=rawCost c e k n+rawCost c e k n+4

theorem executed (c e k : ℕ) (x : Input) (A : Word→Bool):
    ∃s : Data 18,Runs (generator c e k) x A Data.empty s (rawCost c e k x.1) ∧
      s.word=Scratch.Map.records (schedule c e k x):=by
  let n:=x.1
  let d:=Fields.root k n
  let Q:=quota_ c e n
  have init : Runs (readRoot k) x A Data.empty (hold n d 0 0 0 0 [] 0) (rootFee n k):=root_control x k A
  have full:=run_arith x A (0:ℤ) (set_ c e n d [])
  have pos : 0<Q:=by dsimp [Q,quota_,base_];positivity
  exact ⟨_,run_join (run_join init full) (sweep_actual x d Q pos A),rfl⟩

theorem price_bound (c e k : ℕ):PolyBound (charged_ c e k):=by
  have N:=PolyBound.identity
  have base:PolyBound (base_ c):=N.add (PolyBound.constant (c+2))
  have Q:PolyBound (quota_ c e):=base.pow (e+2)
  have root:PolyBound (Fields.root k):=N.dominated (RootMachine.at_most k)
  have hi:PolyBound (fun n=>Sparse.limit (quota_ c e n)):=((PolyBound.constant 69696).mul ((Q.add (PolyBound.constant 1)).pow 4)).dominated
    (fun n=>Sparse.polynomial_limit _)
  have B:PolyBound (fun n=>limit_ n (Fields.root k n) (quota_ c e n)):=((N.add root).add hi).add (PolyBound.constant 1)
  have rounds_ : PolyBound (fun n=>fee n (Fields.root k n) (quota_ c e n)):=B.mul ((round_polynomial.comp B).add (PolyBound.constant 2))
  have raw_ : PolyBound (rawCost c e k):=((((root_price k).add (PolyBound.constant 1)).add (polynomial c e)).add (PolyBound.constant 1)).add rounds_
  exact (raw_.add raw_).add (PolyBound.constant 4)

theorem printed (c e k : ℕ) :
    PrintsWithin (warm (generator c e k)) (port 18) (fun x=>Fields.word (Scratch.Map.records (schedule c e k x))) (charged_ c e k):=by
  apply compiled_print (generator c e k) _ (rawCost c e k) (rawCost c e k)
  · intro x;rw [Fields.bits_word];exact executed c e k x (fun _=>false)
  · intro x;obtain ⟨s,h,eq⟩:=executed c e k x (fun _=>false)
    have le:=digit_count h;rw [eq] at le
    simpa only [Fields.word,Data.empty,List.length_nil,Nat.zero_add] using le

theorem original (L : Language) (c e k : ℕ) (small : ∀n,(Sparse.slice L n).card≤c*(n+1)^e) :
    PolyBound (charged_ c e k) ∧ PrintsWithin (warm (generator c e k)) (port 18)
      (fun x=>Fields.word (Scratch.Map.records (schedule c e k x))) (charged_ c e k) ∧ ∀x,
      (schedule c e k x).length=quota_ c e x.1 ∧
      ((∀q∈schedule c e k x,Sparse.queryLanguage L (k+1) (Fields.word q))↔L x):=by
  refine ⟨price_bound c e k,printed c e k,fun x=>⟨count x _ _,?_⟩⟩
  exact correct L (k+1) x _ _ (Fields.minima k x.1).1
    ((Nat.mul_le_mul_left _ (small x.1)).trans_lt (enough c e x.1))

end Paper7.CircuitLanguages.Preparation.PolynomialPrimes
#print axioms Paper7.CircuitLanguages.Preparation.PolynomialPrimes.original
