import Paper7.ReductionVerifierCNF

/-! Fixed polynomial size bounds retain their constants and exponents
outside the input quantifier. This file concerns sizes, not machine time. -/
namespace Paper7.ReductionLanguages
open DefinitionalCNF

def PolyBound (f : ℕ→ℕ) : Prop := ∃c d : ℕ,∀N,f N≤c*(N+1)^d

namespace PolyBound

theorem constant (c : ℕ) : PolyBound (fun _=>c) := ⟨c,0,by simp⟩

theorem identity : PolyBound id := ⟨1,1,by intro N;simp⟩

theorem dominated {f g : ℕ→ℕ} (h : PolyBound g) (le : ∀N,f N≤g N) : PolyBound f := by
  obtain ⟨c,d,bound⟩:=h
  exact ⟨c,d,fun N=>(le N).trans (bound N)⟩

theorem add {f g : ℕ→ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun N=>f N+g N) := by
  obtain ⟨c,d,bf⟩:=hf
  obtain ⟨e,k,bg⟩:=hg
  refine ⟨c+e,d+k,fun N=>?_⟩
  have ff: f N≤c*(N+1)^(d+k):=(bf N).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega)))
  have gg: g N≤e*(N+1)^(d+k):=(bg N).trans
    (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by omega) (by omega)))
  calc
    f N+g N≤c*(N+1)^(d+k)+e*(N+1)^(d+k):=Nat.add_le_add ff gg
    _=(c+e)*(N+1)^(d+k):=by ring

theorem mul {f g : ℕ→ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun N=>f N*g N) := by
  obtain ⟨c,d,bf⟩:=hf
  obtain ⟨e,k,bg⟩:=hg
  refine ⟨c*e,d+k,fun N=>?_⟩
  calc
    f N*g N≤(c*(N+1)^d)*(e*(N+1)^k):=Nat.mul_le_mul (bf N) (bg N)
    _=(c*e)*(N+1)^(d+k):=by rw [pow_add];ring

theorem pow {f : ℕ→ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun N=>f N^k) := by
  obtain ⟨c,d,bf⟩:=hf
  refine ⟨c^k,d*k,fun N=>?_⟩
  calc
    f N^k≤(c*(N+1)^d)^k:=Nat.pow_le_pow_left (bf N) k
    _=c^k*(N+1)^(d*k):=by rw [mul_pow,pow_mul]

theorem comp {f g : ℕ→ℕ} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (f ∘ g) := by
  obtain ⟨c,d,bf⟩:=hf
  obtain ⟨e,k,bg⟩:=hg.add (constant 1)
  refine ⟨c*e^d,k*d,fun N=>?_⟩
  calc
    f (g N)≤c*(g N+1)^d:=bf (g N)
    _≤c*(e*(N+1)^k)^d:=Nat.mul_le_mul_left c (Nat.pow_le_pow_left (bg N) d)
    _=(c*e^d)*(N+1)^(k*d):=by rw [mul_pow,pow_mul];ring

end PolyBound

open WordSimulation.MultiTape

theorem step_polynomial (q k B : ℕ) : PolyBound (stepPrice q k B) := by
  have h:=PolyBound.identity
  have c:=PolyBound.constant
  exact ((c (k*B)).mul ((h.mul (c 2)).add (c 1))).add (c (transitionPrice q k B)) |>.add
    (((c q).add (((c k).mul h).add (((c k).mul h).mul (c B)))).mul
      (((c 6).mul h).add (c 3)))

def Verifier.envelope (V : Verifier) (c d N : ℕ) : ℕ :=
  let w:=c*(N+1)^d
  let u:=(N+1)+(N+w)
  let t:=V.coefficient*(u+1)^V.degree
  2+t*stepPrice V.decider.q V.decider.k 2 (windowSize u t)

theorem Verifier.envelope_poly (V : Verifier) (c d : ℕ) : PolyBound (V.envelope c d) := by
  have n:=PolyBound.identity
  have one:=PolyBound.constant 1
  have two:=PolyBound.constant 2
  have witness:PolyBound (fun N=>c*(N+1)^d):=⟨c,d,fun _=>le_rfl⟩
  have source:PolyBound (fun N=>(N+1)+(N+c*(N+1)^d)):=(n.add one).add (n.add witness)
  have clock:= (PolyBound.constant V.coefficient).mul ((source.add one).pow V.degree)
  have window:=((two.mul clock).add source).add one
  exact two.add (clock.mul ((step_polynomial V.decider.q V.decider.k 2).comp window))

theorem Verifier.polynomial_size (V : Verifier) (c d : ℕ) :
    ∃a b : ℕ,∀x : Input,
      let w:=c*(x.1+1)^d
      (w+(V.block x w).gates)+(V.numberedFormula x w).length≤a*(x.1+1)^b := by
  have wit:PolyBound (fun N=>c*(N+1)^d):=⟨c,d,fun _=>le_rfl⟩
  obtain ⟨a,b,cost⟩:=((wit.add ((PolyBound.constant 5).mul (V.envelope_poly c d))).add (PolyBound.constant 1))
  refine ⟨a,b,fun x=>?_⟩
  have gates := V.block_price x (c*(x.1+1)^d)
  change (V.block x (c*(x.1+1)^d)).gates≤V.envelope c d x.1 at gates
  have clauses:=(V.numbered_size x (c*(x.1+1)^d)).1
  have bound:=cost x.1
  dsimp only at bound ⊢
  omega

theorem np_polynomial_formula {L : Language} (h : NP L) :
    ∃V : Verifier,∃c d a b : ℕ,∀x : Input,
      let w:=c*(x.1+1)^d
      (L x↔∃z,Holds (V.numberedFormula x w) z) ∧
      (w+(V.block x w).gates)+(V.numberedFormula x w).length≤a*(x.1+1)^b ∧
      (∀cl∈V.numberedFormula x w,cl.length≤3) := by
  obtain ⟨V,c,d,correct⟩:=np_formula h
  obtain ⟨a,b,bound⟩:=V.polynomial_size c d
  exact ⟨V,c,d,a,b,fun x=>⟨correct x,bound x,(V.numbered_size x _).2⟩⟩

#print axioms Verifier.polynomial_size
#print axioms np_polynomial_formula
end Paper7.ReductionLanguages
