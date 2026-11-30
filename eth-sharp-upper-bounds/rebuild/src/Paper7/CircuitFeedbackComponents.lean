import Paper7.CircuitFeedbackWarshall

namespace Paper7.CircuitBlocks.Feedback.Matrix
open Boundary Boundary.Source
open NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def history (w g:ℕ):ℕ→List (Signal w g)
  | 0=>[]
  | i+1=>if h:i<w+g then unrank ⟨i,h⟩::history w g i else history w g i

theorem in_history (w g i:ℕ) (s:Signal w g) (h:addr s < i):s∈history w g i:=by
  induction i with
  | zero=>omega
  | succ i ih=>
    by_cases lt:i<w+g
    · rw [history,dif_pos lt,List.mem_cons]
      by_cases old:addr s < i
      · exact Or.inr (ih old)
      · have eq:addr s=i:=by omega
        exact Or.inl ((address_inj ..).mp (eq.trans (addr_unrank (w:=w) (g:=g) ⟨i,lt⟩).symm))
    · rw [history,dif_neg lt];exact ih ((addr_lt s).trans_le (by omega))

theorem layers (p:Graph w g) (X:Cut w g) (i:ℕ) (hi:i≤w+g) (a b:Signal w g):
    layer (initial w g (encodedCut X) (valueAt p)) i (addr a) (addr b)=floyd (adjacent p X) (history w g i) a b:=by
  induction i generalizing a b with
  | zero=>exact initial_scope p X a b
  | succ i ih=>
    have lt:i<w+g:=hi
    let u:=unrank (w:=w) (g:=g) ⟨i,lt⟩
    have ru:addr u=i:=addr_unrank ..
    simp only [history,dif_pos lt,floyd,layer,pivot]
    have left_:=ih lt.le a u;have right_:=ih lt.le u b
    rw [ru] at left_ right_
    exact congrArg₂ (· || ·) (ih lt.le a b) (congrArg₂ (· && ·) left_ right_)

theorem components (p:Graph w g) (X:Cut w g) (a b:Signal w g):
    layer (initial w g (encodedCut X) (valueAt p)) (w+g) (addr a) (addr b)=connected p X a b:=by
  rw [layers p X _ le_rfl a b]
  apply Bool.eq_iff_iff.mpr
  rw [complete _ _ (fun s=>in_history w g _ s (addr_lt s)),connected_iff]

def closure (W G U D X H:Term k):Family k:=.seq (code W G U D X H) (sweep U H)

theorem computed (W G U D X H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (cut:Cut w g)
    (wi:W.eval v=w) (gs:G.eval v=g) (total_:U.eval v=w+g)
    (rs:D.eval v+g*(w+g)≤H.eval v) (cs:X.eval v+(w+g)≤H.eval v)
    (data_:Board m (D.eval v) g (w+g) (valueAt p)) (flags:∀i<w+g,m (X.eval v+i:ℕ)=encodedCut cut i):
    let out:=rows 0 m ((closure W G U D X H).rows v);let a:=(slab H U U).eval v
    (∀s t:Signal w g,out (a+addr s*(w+g)+addr t:ℕ)=connected p cut s t) ∧ agree (H.eval v) out m:=by
  let base:=rows 0 m ((code W G U D X H).rows v)
  have readable:=written W G U D X H v m (encodedCut cut) (valueAt p) (by rwa [gs,total_]) (by rwa [total_])
    (by rwa [gs,total_]) (by rwa [total_])
  let f:=initial w g (encodedCut cut) (valueAt p)
  have valid:Board base (H.eval v) (U.eval v) (U.eval v) f:=by
    simpa only [wi,gs,f] using readable.1
  have done_:=swept U H v base f valid
  simp only [closure,Family.rows,rows_append]
  refine ⟨fun s t=>?_,fun j hj=>(done_.2 j hj).trans (readable.2 j hj)⟩
  have bit:=done_.1 (addr s) ((addr_lt s).trans_eq total_.symm) (addr t) ((addr_lt t).trans_eq total_.symm)
  rw [total_] at bit
  exact bit.trans (components p cut s t)

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.components
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.computed

