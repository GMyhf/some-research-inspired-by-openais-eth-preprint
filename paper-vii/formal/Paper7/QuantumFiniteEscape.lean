import Paper7.QuantumReachableAbsorption

/-! A common genuine finite escape horizon exists for all transient
configurations. Each row loses at least a full cylinder of fair-bit
mass by this horizon; zero-length paths and empty state spaces are
covered by the same bound. -/
namespace Paper7.QuantumCoin
open QuantumFiniteAbsorption
theorem absorbed_path (m:Table S) (q:Bool⊕S) (w:List Bool) (b:Bool) (stop_:run m q w=.inl b):
    (1/2:ℝ)^w.length≤law m (fun _=>true) w.length q:=by
  induction w generalizing q with
  | nil=>change q=.inl b at stop_;subst q;norm_num [law]
  | cons a w ih=>
    have side:=ih (advance m q a) stop_
    have other:0≤law m (fun _=>true) w.length (advance m q (!a)):=(range_ ..).1
    rw [List.length_cons,pow_succ,law];cases a <;>norm_num at side other ⊢ <;>linarith
theorem uniform_escape [Fintype S] (m:Table S) (live:Live m):∃N:ℕ,
    0<(1/2:ℝ)^N ∧ ∀s,0≤survival m (.inr s) N ∧ survival m (.inr s) N≤1-(1/2:ℝ)^N:=by
  classical
  choose w b run_ using live
  let N:=Finset.univ.sup (fun s=> (w s).length)
  refine ⟨N,by positivity,?_⟩;intro s
  have len:(w s).length≤N:=Finset.le_sup (s:=Finset.univ) (f:=fun u=>(w u).length) (Finset.mem_univ s)
  have prob:=absorbed_path m (.inr s) (w s) (b s) (run_ s)
  have mono:=growing m (fun _=>true) (.inr s) len
  have decay:(1/2:ℝ)^N≤(1/2:ℝ)^(w s).length:=pow_le_pow_of_le_one (by norm_num) (by norm_num) len
  exact ⟨above ..,sub_le_sub_left (decay.trans (prob.trans mono)) 1⟩
#print axioms uniform_escape
end Paper7.QuantumCoin
