import Paper7.NormalBarrierSparseWalshCICondenserLinear

/-! Extension-field messages and seed outputs are relabelled by
injections. The expansion guarantee holds on the actual binary cube. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier Finset Polynomial
open scoped BigOperators Polynomial Classical
variable {K : Type*} [Field K] [Fintype K] [Algebra F K] {g : K[X]}

def visited {I D B : Type*} [Fintype D] (h : D→I→B) (S : Finset I) : Finset (D×B) :=
  (S×ˢ (univ:Finset D)).image (fun x=>(x.2,h x.2 x.1))

theorem relabel {I J D B V : Type*} [Fintype D] (h : D→J→B) (f : I↪J) (e : B↪V) (S : Finset I) :
    (visited (fun a x=>e (h a (f x))) S).card=(visited h (S.map f)).card := by
  let emb : D×B ↪ D×V := (Function.Embedding.refl D).prodMap e
  suffices same : visited (fun a x=>e (h a (f x))) S=(visited h (S.map f)).map emb by rw [same,card_map]
  ext z
  rw [visited,mem_image,mem_map]
  constructor
  · rintro ⟨⟨x,a⟩,ha,rfl⟩
    refine ⟨(a,h a (f x)),mem_image.mpr ⟨(f x,a),?_,rfl⟩,rfl⟩
    exact mem_product.mpr ⟨mem_map.mpr ⟨x,(mem_product.mp ha).1,rfl⟩,mem_univ _⟩
  · rintro ⟨_,h0,rfl⟩
    obtain ⟨⟨p,a⟩,ha,rfl⟩:=mem_image.mp h0
    obtain ⟨x,hx,rfl⟩:=mem_map.mp (mem_product.mp ha).1
    exact ⟨(x,a),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩

theorem binary_expansion (gm : g.Monic) [Fact (Irreducible g)] [CharP (AdjoinRoot g) 2]
    (gp : 0<g.natDegree) (cap : w≤g.natDegree) (basis : K≃ₗ[F]X d)
    (b m : ℕ) (S : Finset (X w)) (small : S.card≤(2^b)^m) :
    (Fintype.card K-m*((2^b-1)*(g.natDegree-1)))*S.card ≤
      (visited (fun a x=>seed gm basis w b m a x) S).card := by
  let f : X w ↪ AdjoinRoot g := ⟨message g w,message_injective gm gp cap⟩
  let e: (Fin m→K)↪X (m*d) := (flatten basis m).toEquiv.toEmbedding
  let h : K→AdjoinRoot g→Fin m→K := fun a z=>output gm (2^b) m z a
  have eq: (visited (fun a x=>seed gm basis w b m a x) S).card=(neighbors gm (2^b) m (S.map f)).card := by
    calc
      _=(visited (fun a x=>e (h a (f x))) S).card := by apply congrArg Finset.card;congr 1
      _=(visited h (S.map f)).card := relabel h f e S
      _=_ := by
        apply congrArg Finset.card;ext z;simp [visited,neighbors,h]
  rw [eq]
  simpa only [card_map] using expansion gm gp (Nat.two_pow_pos b) m (S.map f) (by rwa [card_map])

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.binary_expansion
