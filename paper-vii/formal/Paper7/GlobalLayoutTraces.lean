import Paper7.GlobalLayoutCube

/-! Only transcripts realized on the raw input cube are summed. A leaf's
indicator is tested against the original raw input, with the entire
prior history already fixed when a word-equality test is specified. -/
noncomputable section
namespace Paper7.GlobalLayout.Cube
open Finset MvPolynomial BooleanSection
open scoped BigOperators Classical
variable {m K:ℕ}
abbrev Input (m K:ℕ):=Query.Address m K→Bool

theorem trace_bound {T:Type} (pos:0<K) (code:Input m K→T)
    (same:∀x y,code x=code y→(wins x↔wins y)) (work:Input m K→ℕ)
    (indicator:Input m K→P (Query.Address m K))
    (spec:∀x y,value (indicator x) y=if code y=code x then 1 else 0)
    (charge:∀x,(indicator x).totalDegree≤work x):
    ∃x:Input m K,¬wins x ∧ m*K≤work x:=by
  let V:=Set.range code
  letI:Fintype V:=(Set.finite_range code).fintype
  let rep (t:V):Input m K:=Classical.choose t.property
  have pick (t:V):code (rep t)=t.val:=Classical.choose_spec t.property
  let term (t:V):P (Query.Address m K):=if wins (rep t) then 0 else indicator (rep t)
  let p:=∑t:V,term t
  have ev (y:Input m K):value p y=rejects y:=by
    let j:V:=⟨code y,y,rfl⟩
    have at_ (i:V):value (term i) y=if i=j then rejects y else 0:=by
      have e:code y=code (rep i)↔i=j:=by rw [pick];exact ⟨fun h=>Subtype.ext h.symm,fun h=>congrArg Subtype.val h.symm⟩
      by_cases eq:i=j
      · rw [if_pos eq]
        have w:=same y (rep i) (e.mpr eq)
        by_cases win:wins y
        · simp [term,w.mp win,rejects,win,value]
        · have lose:¬wins (rep i):=fun a=>win (w.mpr a)
          simp [term,lose,spec,e.mpr eq,rejects,win]
      · simp only [term,if_neg eq];split
        · simp [value]
        · rw [spec,if_neg (fun h=>eq (e.mp h))]
    change eval _ (∑t:V,term t)=_;rw [map_sum];change ∑t:V,value (term t) y=_
    simp_rw [at_];simp
  by_contra! low
  have exists_no:∃x:Input m K,¬wins x:=⟨fun _=>false,by intro ⟨i,h⟩;have:=h ⟨0,pos⟩;contradiction⟩
  obtain ⟨x,hx⟩:=exists_no
  have nonzero:=low x hx
  have deg:p.totalDegree≤m*K-1:=by
    apply totalDegree_finsetSum_le;intro t _
    unfold term;split
    · simp
    · rename_i h;have:=low (rep t) h;have:=charge (rep t);omega
  have:=full pos p ev;omega

inductive Reader (A:Type) where
  | done (answer:Bool)
  | query (n:ℕ) (reply:(A→Bool)→Fin n) (test:Fin n→P A) (fee:Fin n→ℕ)
      (bit:∀v x,value (test v) x=if reply x=v then 1 else 0)
      (degree:∀v,(test v).totalDegree≤fee v) (next:Fin n→Reader A)

namespace Reader
variable {A:Type}
def result (x:A→Bool):Reader A→Bool
  | .done b=>b | .query _ q _ _ _ _ c=>result x (c (q x))
def log (x:A→Bool):Reader A→List ℕ
  | .done _=>[] | .query _ q _ _ _ _ c=>(q x).val::log x (c (q x))
def paid (x:A→Bool):Reader A→ℕ
  | .done _=>0 | .query _ q _ f _ _ c=>f (q x)+paid x (c (q x))
def trace (x:A→Bool):Reader A→P A
  | .done _=>1 | .query _ q t _ _ _ c=>t (q x)*trace x (c (q x))

theorem equal_log (c:Reader A) (x y:A→Bool) (h:log x c=log y c):result x c=result y c:=by
  induction c with
  | done=>rfl
  | query n q t f b d c ih=>
    simp only [log,List.cons.injEq] at h
    have eq:q x=q y:=Fin.ext h.1
    simp only [result];rw [←eq];apply ih;simpa [eq] using h.2

theorem charged (c:Reader A) (x:A→Bool):(trace x c).totalDegree≤paid x c:=by
  induction c with
  | done=>simp [paid,trace]
  | query n q t f b d c ih=>exact (totalDegree_mul ..).trans (Nat.add_le_add (d _) (ih _))

theorem indicator (c:Reader A) (x y:A→Bool):value (trace x c) y=if log y c=log x c then 1 else 0:=by
  induction c with
  | done=>simp [trace,value,log]
  | query n q t f b d c ih=>
    change value (t (q x)*trace x (c (q x))) y=_
    rw [show value (t (q x)*trace x (c (q x))) y=value (t (q x)) y*value (trace x (c (q x))) y from map_mul ..,b,ih]
    by_cases eq:q y=q x
    · simp [log,eq]
    · have ne:(q y).val≠(q x).val:=fun h=>eq (Fin.ext h)
      simp [log,eq,ne]

theorem realized (pos:0<K) (c:Reader (Query.Address m K))
    (exact_:∀x,result x c=true↔wins x):∃x,¬wins x ∧ m*K≤paid x c:=by
  apply trace_bound pos (fun x=>log x c) _ (fun x=>paid x c) (fun x=>trace x c) (fun x y=>by rw [indicator];split <;> rfl) (charged c)
  intro x y h;rw [←exact_,←exact_,equal_log c x y h]

end Reader
end Paper7.GlobalLayout.Cube
#print axioms Paper7.GlobalLayout.Cube.Reader.realized
