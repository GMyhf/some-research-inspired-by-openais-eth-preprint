import Paper7.NormalBarrierSparseWalshCIPublicFamily
import Paper7.NormalBarrierModulusPhysicalOriginal

/-! For the actual CI seed degree the original physical irreducible
search is polynomial in the ambient width. Its concrete least word is
used for the seed field. Either enumeration of the field elements
gives the condenser expansion once all binary field operations use
that same word. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery BinaryModulus TraceSlices Condenser Parameters
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Polynomial Finset

def index_ (k : ℕ) := (Physical.ModulusScan.Search.hit k (2^k)).getD 0
def modulus (k : ℕ) := Physical.ModulusScan.digits k (index_ k)

theorem chosen (k : ℕ) (pos:0<k) : index_ k<2^k ∧ Irreducible (divisor (modulus k)) ∧
    ∀j:ℕ, j < index_ k → ¬Irreducible (divisor (Physical.ModulusScan.digits k j)) := by
  have h:=Physical.ModulusScan.Search.hit_spec k (2^k)
  obtain ⟨i,hi,_,good,_⟩:=Physical.ModulusScan.Search.first_modulus k pos
  cases he:Physical.ModulusScan.Search.hit k (2^k) with
  | none=>
    rw [he] at h
    have bad:=h i hi
    have ok:Physical.ModulusScan.Search.bad k i=false:=(Physical.ModulusScan.none_iff _ pos).mpr good
    rw [ok] at bad;contradiction
  | some i=>
    rw [he] at h
    have eq_:index_ k=i:=by simp [index_,he]
    rw [modulus,eq_]
    refine ⟨h.1,(Physical.ModulusScan.none_iff _ pos).mp h.2.1,?_⟩
    intro j hj irr
    have yes:=h.2.2 j hj
    have no:Physical.ModulusScan.Search.bad k j=false:=(Physical.ModulusScan.none_iff _ pos).mpr irr
    rw [no] at yes;contradiction

theorem physical : ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀k,0<k→
    let P:=A*(k+1)^e
    ∃u≤2^(k+k/2)*P,FileCall.Returns D o (Fields.word (tally k))
      (Fields.word (RawTape.bits (modulus k))) u P := by
  obtain ⟨D,o,A,e,run_⟩:=Physical.ModulusScan.Search.original
  refine ⟨D,o,A,e,?_⟩;intro k hk
  obtain ⟨i,_,irr,least,t,ct,fin⟩:=run_ k hk
  obtain ⟨_,good_,first_⟩:=chosen k hk
  have eq:i=index_ k:=le_antisymm (le_of_not_gt (fun bad=>least _ bad good_)) (le_of_not_gt (fun bad=>first_ _ bad irr))
  rw [eq] at fin;exact ⟨t,ct,fin⟩

set_option maxHeartbeats 1800000 in
theorem field_price (t:ℕ) : ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀w,
    let k:=d t 128 w
    let P:=A*(w+1)^e
    ∃u≤P,FileCall.Returns D o (Fields.word (tally k)) (Fields.word (RawTape.bits (modulus k))) u P := by
  obtain ⟨D,o,F,f,run_⟩:=physical
  let Q:=fun w:ℕ=>(2*(3*128*(w+4)^2+1))^(2*(t+1))
  let price:=fun w:ℕ=> Q w*Q w*(F*(Q w+1)^f)
  have poly:PolyBound price:=by
    have qpoly : PolyBound Q:=by
      dsimp only [Q]
      apply PolyBound.pow;apply PolyBound.mul;exact PolyBound.constant _
      apply PolyBound.add;apply PolyBound.mul;exact PolyBound.constant _
      apply PolyBound.pow;exact PolyBound.add PolyBound.identity (PolyBound.constant _)
      exact PolyBound.constant _
    exact (qpoly.mul qpoly).mul ((PolyBound.constant F).mul ((qpoly.add (PolyBound.constant 1)).pow f))
  obtain ⟨A,e,paid⟩:=poly;refine ⟨D,o,A,e,?_⟩;intro w
  let k:=d t 128 w
  have qle : 2^k≤Q w:=seed_bound t 128 w
  have lim : k≤Q w:=Nat.lt_two_pow_self.le.trans qle
  have b0 : 2^(k+k/2)≤Q w*Q w:=by rw [pow_add];exact Nat.mul_le_mul qle ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 2)).trans qle)
  obtain ⟨u,cu,done_⟩:=run_ k (even_degree t 128 w).2
  have b1:=Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.succ_le_succ lim) f)
  have clock_ : 2^(k+k/2)*(F*(k+1)^f)≤A*(w+1)^e:=(Nat.mul_le_mul b0 b1).trans (paid w)
  have pos:0<2^(k+k/2):=Nat.two_pow_pos _
  exact ⟨u,cu.trans clock_,space_mono done_ ((Nat.le_mul_of_pos_left _ pos).trans clock_)⟩

def library_ (g a : BinaryBasis.Row (δ+1)) (w b m:ℕ) :=
  Vector.ofFn fun t:Fin (2^(δ+1))=>blocks g a (word _ t) (3^outer w) b w m

theorem expansion (g a : BinaryBasis.Row (δ+1)) (good:Irreducible (divisor g))
    (nc:∀z:AdjoinRoot (divisor g),z^3≠decode g a)
    (b w m : ℕ) (S:Finset (X w)) (small:S.card≤(2^b)^m) :
    (2^(δ+1)-m*((2^b-1)*(3^outer w-1)))*S.card≤
      (visited (fun t i=>maps (library_ g a w b m) t i) S).card := by
  let K:=AdjoinRoot (divisor g)
  letI : Fact (Irreducible (divisor g)):=⟨good⟩
  letI : Fintype K:=Fintype.ofEquiv (X (δ+1)) (chart g).toEquiv
  let n:=3^outer w
  let f:=binomial n (decode g a)
  have fp:0<n:=by dsimp [n];positivity
  have gm:f.Monic:=monic_X_pow_sub_C _ fp.ne'
  have deg:f.natDegree=n:=natDegree_X_pow_sub_C
  letI : Fact (Irreducible f):=⟨cubic_tower (outer w) (decode g a) nc⟩
  letI : CharP (AdjoinRoot f) 2:=charP_of_injective_algebraMap (algebraMap F _).injective 2
  let G:=seed gm (chart g).symm w b m
  have h:=binary_expansion gm (by rw [deg];exact fp) (by rw [deg];exact (outer_bounds w).1) (chart g).symm b m S small
  let order_:Fin (2^(δ+1))≃K:=(numbered _).trans (chart g).toEquiv
  have eq (t:Fin (2^(δ+1))) : maps (library_ g a w b m) t=G (order_ t) := by
    simp only [maps,library_,Vector.getElem_ofFn]
    exact (actual_seed g a (word _ t) n fp b w m).trans (congrArg G (chart_packed g ((numbered _) t)).symm)
  simp only [eq]
  rw [relabel_seeds order_ (fun t i=>G t i) S]
  have kc:Fintype.card K=2^(δ+1):=(Fintype.card_congr (chart g).toEquiv).symm.trans (card_cube _)
  rwa [kc,deg] at h

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.field_price
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.expansion

