import Paper7.QuantumReachableAbsorption
import Paper7.QuantumHTH

/-! Restricting to reachable states preserves every finite-word
experiment and its limit. The irrational HTH marginal is therefore
impossible for any finite almost-surely halting fair-coin machine. -/
noncomputable section
namespace Paper7.QuantumCoin
open QuantumFiniteAbsorption
open scoped Classical
def Reached (m:Table S) (start:S):= {s:S//∃w,run m (.inr start) w=.inr s}
def initial (m:Table S) (start:S):Reached m start:=⟨start,[],rfl⟩
def forget {m:Table S} {start:S}:(Bool⊕Reached m start)→Bool⊕S:=Sum.map id Subtype.val
def restricted (m:Table S) (start:S):Table (Reached m start):=fun s b=>
  match h:m s.val b with
  | .inl o=>.inl o
  | .inr t=>.inr ⟨t,by obtain ⟨w,e⟩:=s.property;exact ⟨w++[b],by rw [upon,e];exact h⟩⟩
theorem move (m:Table S) (start:S) (q:Bool⊕Reached m start) (b:Bool):
    forget (advance (restricted m start) q b)=advance m (forget q) b:=by
  cases q with
  | inl r=>rfl
  | inr s=>change forget (restricted m start s b)=m s.val b;unfold restricted;split <;>symm <;>assumption
theorem walk_ (m:Table S) (start:S) (q:Bool⊕Reached m start) (w:List Bool):
    forget (run (restricted m start) q w)=run m (forget q) w:=by
  induction w generalizing q with
  | nil=>rfl
  | cons b w ih=>change forget (run _ (advance _ q b) w)=run _ (advance _ (forget q) b) w;rw [ih,move]
theorem law_ (m:Table S) (start:S) (hit:Bool→Bool) (q:Bool⊕Reached m start) (t:ℕ):
    law (restricted m start) hit t q=law m hit t (forget q):=by
  induction t generalizing q with
  | zero=>cases q <;>rfl
  | succ t ih=>change (_+_)/2=(_+_)/2;rw [ih,ih,move,move]
theorem probability_ (m:Table S) (start:S) (hit:Bool→Bool) (q:Bool⊕Reached m start):
    prob (restricted m start) hit q=prob m hit (forget q):=by simp [prob,law_]
theorem real_live (m:Table S) (start:S) (done:prob m (fun _=>true) (.inr start)=1):Live (restricted m start):=by
  intro s;obtain ⟨w,e⟩:=s.property
  obtain ⟨u,b,h⟩:=live_of_termination m start done w;rw [e] at h
  have eq:=walk_ m start (.inr s) u;change forget _=run m (.inr s.val) u at eq;rw [h] at eq
  exact ⟨u,b,by cases H:run (restricted m start) (.inr s) u with
    | inl o=>rw [H] at eq;exact congrArg Sum.inl (Sum.inl.inj eq)
    | inr t=>rw [H] at eq;exact False.elim (Sum.noConfusion eq)⟩
theorem finite_rational [Fintype S] (m:Table S) (start:S) (done:prob m (fun _=>true) (.inr start)=1):
    ∃q:ℚ,prob m id (.inr start)=(q:ℝ):=by
  letI:Fintype (Reached m start):=Subtype.fintype _
  obtain ⟨v,h⟩:=rational (restricted m start) (real_live m start done)
  exact ⟨v (initial m start),(probability_ m start id (.inr (initial m start))).symm.trans (h _)⟩
theorem impossible [Fintype S] (m:Table S) (start:S) (done:prob m (fun _=>true) (.inr start)=1):
    prob m id (.inr start)≠Complex.normSq (QuantumSegments.standard QuantumHTH.gates false false):=by
  intro eq;obtain ⟨q,h⟩:=finite_rational m start done
  exact QuantumHTH.irrational ⟨q,h.symm.trans eq⟩
#print axioms impossible
end Paper7.QuantumCoin
end
