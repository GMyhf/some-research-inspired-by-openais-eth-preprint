import Paper7.CircuitLanguageExactWidthNamedMedia

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open NativeBoolean Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactMemory Cuboid ResidueVerdict

def Prefix (h : List Symbol) (u : ℕ):Prop:=(∀j<u,h[j]?=some .tick) ∧ h[u]?≠some .tick
theorem prefix_streak (h : List Symbol) (u : ℕ):Prefix h u↔u=streak h:=by
  induction h generalizing u with
  | nil=>
    cases u with
    | zero=>simp [Prefix,streak]
    | succ u=>simp only [Prefix,List.getElem?_nil,reduceCtorEq,streak,List.takeWhile_nil,List.length_nil,Nat.succ_ne_zero,iff_false]
              intro all_;exact all_.1 0 (Nat.succ_pos _)
  | cons b h ih=>
    cases u with
    | zero=>cases b <;>simp [Prefix,streak,tick?]
    | succ u=>
      have exact_:Prefix (b::h) (u+1)↔b=.tick ∧ Prefix h u:=by
        constructor
        · rintro ⟨all_,stop⟩
          have first:=all_ 0 (Nat.succ_pos u)
          refine ⟨Option.some.inj first,fun j hj=>?_,?_⟩
          · exact all_ (j+1) (by omega)
          · exact stop
        · rintro ⟨rfl,p,stop⟩;refine ⟨?_,stop⟩
          intro j hj;cases j with | zero=>rfl | succ j=>exact p j (by omega)
      rw [exact_,ih]
      cases b <;>simp [streak,tick?]

def history (D : Description) (t : ℕ):=(D.write.take t).reverse
theorem history_cell (D : Description) (t j : ℕ) (cap:t≤D.write.length):
    (history D t)[j]?=if j<t then D.write[t-1-j]? else none:=by
  have len:(D.write.take t).length=t:=by rw [List.length_take,Nat.min_eq_left cap]
  have data:(history D t).length=t:=by rw [history,List.length_reverse,len]
  by_cases small:j<t
  · rw [if_pos small,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
    simp only [history,List.getElem_reverse,len,List.getElem_take]
  · rw [if_neg small,List.getElem?_eq_none (by omega)]
theorem remaining (D : Description) (t n : ℕ) (cap:t≤D.write.length):
    (history D t).drop n=history D (t-n):=by
  simp only [history,List.drop_reverse,List.length_take,Nat.min_eq_left cap,List.take_take,Nat.min_eq_left (Nat.sub_le t n)]

def previous (t j : Term k):Formula k:=.branch (t.minus j) (.constant 0) (.fixed false)
  (lane_ ((t.minus (.constant 1)).minus j) 0)
theorem previous_value (D : Description) (N t j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:Ready (raw D) m ((capacity N).eval v) 0) (n:D.write.length≤N.eval v) (tfit:t.eval v≤D.write.length):
    (previous t j).value v m=true↔(history D (t.eval v))[j.eval v]?=some .tick:=by
  rw [previous,UniformTableau.branch_value,history_cell D _ _ tfit]
  by_cases fit:j.eval v<t.eval v
  · rw [if_neg (by change t.eval v-j.eval v≠0;omega),if_pos fit,lane_value D N _ 0 v m H (by change t.eval v-1-j.eval v≤_;omega)]
    have ix:t.eval v-1-j.eval v<D.write.length:=by omega
    change digits (Streaming.sym .blank D.write (t.eval v-1-j.eval v:ℕ)) 0=true↔_
    rw [List.getElem?_eq_getElem ix]
    simp only [Streaming.sym,if_neg (Int.natCast_nonneg _).not_gt,Int.toNat_natCast,List.getElem?_eq_getElem ix,Option.getD_some]
    cases D.write[t.eval v-1-j.eval v] with
    | tick=>decide
    | divider=>decide
    | literal b=>cases b <;>decide
    | finish k=>cases k <;>decide
    | blank=>decide
  · rw [if_pos (by change t.eval v-j.eval v=0;omega),if_neg fit];exact ⟨Bool.noConfusion,fun h=>Option.noConfusion h⟩

def checkRun (t u : Term k):Formula k:=Formula.binary (· && ·)
  (every u (previous t.up (.var (Fin.last k)))) (Formula.same false (previous t u))
theorem check_run (D : Description) (N t u : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:Ready (raw D) m ((capacity N).eval v) 0) (n:D.write.length≤N.eval v) (fit:t.eval v≤D.write.length):
    (checkRun t u).value v m=true↔u.eval v=streak (history D (t.eval v)):=by
  rw [←prefix_streak,checkRun,Formula.binary_value,Bool.and_eq_true,every_iff,Formula.same_value,decide_eq_true_eq]
  have it (j : ℕ):(previous t.up (.var (Fin.last k))).value (extend v j) m=true↔(history D (t.eval v))[j]?=some .tick:=by
    have keep:Ready (raw D) m ((capacity N.up).eval (extend v j)) 0:=by simpa only [capacity_value,Term.lifted] using H
    simpa only [Term.lifted,Term.eval,extend,Fin.lastCases_last] using previous_value D N.up t.up (.var (Fin.last k)) (extend v j) m keep
      (by simpa only [Term.lifted] using n) (by simpa only [Term.lifted] using fit)
  have end_:=previous_value D N t u v m H n fit
  simp only [←Bool.not_eq_true,end_,it,Prefix]

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.check_run
