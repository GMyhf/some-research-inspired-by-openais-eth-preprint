import Paper7.FinitePrecisionAtomicPins

/-! Gate-level links between the atomic pairing, the actual parity circuit,
and each path of its bounded-height extraction. -/

namespace Paper7.FinitePrecision.AtomicPins

open Paper7.TreeDescent Paper7.HomogeneousCompilation ParityCircuit

variable {I:Type*} {side:I→ℕ}

theorem stageWord (caps:List ℕ) {w f} (a:WordGate side w f) : Staged side caps w f := by
  induction a with
  | input w i=>exact .input caps w i
  | constant w z=>exact .constant caps w z
  | add _ _ a b=>exact a.add b
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.mul b
  | reciprocal _ h a=>exact a.reciprocal h
  | project h _ a=>exact a.project h

theorem exprSubst {K:Type} (w:ℕ) (e:Expr ℤ K) (g:K→Box side→Word w)
    (h:∀k,WordGate side w (g k)) :
    WordGate side w (fun x=>e.evalMap (Int.castRingHom (Word w)) (fun k=>g k x)) := by
  induction e with
  | atom a=>cases a with
    | inl k=>exact h k
    | inr z=>exact .constant w z
  | binary o _ _ a b=>cases o with
    | add=>exact a.add b
    | mul=>exact a.mul b

theorem stagedParity {caps w} {f:Box side→Word w} (g:Staged side caps w f) :
    Staged side caps w (fun x=>parity w (f x)) := by
  have hi (m:ℕ) : Staged side caps w (fun x=>NativeEscape.sharpenIter m (f x)) := by
    induction m with
    | zero=>exact g
    | succ m ih=>
      have h:Staged side caps w (fun x=>(NativeEscape.sharpenIter m (f x))^2*
          ((3:Word w)-2*(NativeEscape.sharpenIter m (f x)))) := by
        simpa only [Int.cast_ofNat,pow_two] using
          (ih.mul ih).mul ((Staged.constant caps w 3).sub ((Staged.constant caps w 2).mul ih))
      exact h
  simpa only [parity,iter_eval] using hi (Nat.clog 2 w)

theorem stagedDigit (w j:ℕ) {caps:List ℕ} {f:Box side→Word (width w j)}
    (g:Staged side caps (width w j) f) :
    Staged side (List.replicate j 1++caps) w (fun x=>digit w j (f x)) := by
  induction j generalizing caps with
  | zero=>exact stagedParity g
  | succ j ih=>
    have a:Staged side caps (1+width w j) (fun x=>remainder (1+width w j) (f x)) :=
      g.sub (stagedParity g)
    have hd:Staged side (1::caps) (width w j) (fun x=>next (width w j) (f x)) := by
      apply Staged.divide (b:=1) (a:=1) le_rfl a
      intro x
      have hh:=(next_correct (width w j) (f x).val).1
      simpa only [pow_one,ZMod.natCast_zmod_val] using hh
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append,digit] using ih hd

noncomputable def central {r P} (s:Fin r→ℕ) (base t:ℕ) (x:Pins r P) : Word 1 :=
  let a:=(pairExpr (residual s base)).compile.evalMap (Int.castRingHom (Word (width 1 t)))
    (fun i=>(x i).val) ()
  digit 1 t a

theorem central_correct {r P} (s:Fin r→ℕ) (j base:ℕ) (h:∀i,base≤s i) (hj:base≤j) (x:Pins r P) :
    central s base (j-base) x=(bit s j x:Word 1) := by
  rw [central,pair_eval,digit_correct,shifted_bit s base j h hj,Int.cast_natCast]

theorem central_staged {r P} (s:Fin r→ℕ) (j base:ℕ) (h:∀i,base≤s i) (hj:base≤j) :
    Staged (sides r P) (List.replicate (j-base) 1) 1 (fun x=>(bit s j x:Word 1)) := by
  let t:=j-base
  have hg:=stagedDigit 1 t (stageWord [] (countGate (P:=P) (residual s base) (width 1 t)))
  have eq (x:Pins r P) : digit 1 t (count (residual s base) x:Word (width 1 t))=(bit s j x:Word 1) := by
    simpa only [central,pair_eval,t] using central_correct s j base h hj x
  simpa only [List.append_nil,eq,t] using hg

def wordCost {r} (s:Fin r→ℕ) (base t:ℕ) :=
  (pairExpr (residual s base)).compile.gates+instructions 1 t

theorem wordCost_bound {r} (s:Fin r→ℕ) (base t:ℕ) :
    wordCost s base t≤3*r+(t+1)*(4*Nat.clog 2 (t+1)+2) := by
  rw [wordCost,pair_cost]
  exact Nat.add_le_add_left (by simpa only [Nat.add_comm 1 t] using instructions_bound 1 t) _

theorem terminal_upper {r P} (s:Fin r→ℕ) (j base:ℕ) (h:∀i,base≤s i) (hj:base≤j) :
    WordTerminal 1 (binLoss (j-base)) (bit (P:=P) s j) := by
  let t:=j-base
  let w:=binLoss t+1
  let A:=count (P:=P) (residual s base)
  let g: Pins r P→Word w:=fun x=>(binNumerator t 1).compile.evalMap (Int.castRingHom (Word w))
    (fun _=>A x) ()
  refine ⟨g,?_,?_⟩
  · have hg:=exprSubst w (binNumerator t 1) (fun _ x=>(A x:Word w)) (fun _=>countGate _ w)
    simpa only [g,expr_compile] using hg
  · intro x
    have e : g x=(((2^(binLoss t)*(A x).choose (2^t):ℕ)):Word w) := binNumerator_values t 1 (A x)
    rw [e]
    have hs (q:ℕ) : 2^(binLoss t)∣(((2^(binLoss t)*q:ℕ):Word w)).val ∧
        publicShift 1 (binLoss t) ((2^(binLoss t)*q:ℕ):Word w)=(q:Word 1) := by
      simpa [Paper7.ProductContraction.normalizeWord,narrow,w] using
        Paper7.ProductContraction.normalize_multiple (binLoss t) (binLoss t) 1 le_rfl (q:ℤ)
    obtain ⟨hl,he⟩:=hs ((A x).choose (2^t))
    refine ⟨hl,he.trans ?_⟩
    rw [shifted_bit s base j h hj,Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_power_two_digit (A x) t)

#print axioms central_correct
#print axioms central_staged
#print axioms wordCost_bound
#print axioms terminal_upper

end Paper7.FinitePrecision.AtomicPins
