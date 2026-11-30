import Paper7.FinitePrecisionPathPrices

/-! Retain the actual typed numerator width beside every quotient
exponent on every path of the original independent-box gate syntax. -/
namespace Paper7.FinitePrecision.QuotientNumerators
variable {ι:Type*} {side:ι→ℕ}

abbrev Prices:=List (List (ℕ×ℕ))
def exponents (r:Prices):List (List ℕ):=r.map (List.map Prod.fst)
theorem appended (l r:Prices):exponents (l++r)=exponents l++exponents r:=List.map_append
theorem prefixed (r:Prices) (a w:ℕ):exponents (r.map ((a,a+w)::·))=(exponents r).map (a::·):=by
  simp only [exponents,List.map_map]
  rfl

inductive Recorded (side:ι→ℕ):Prices→(w:ℕ)→(Box side→Word w)→Prop
  | input (w:ℕ) (i:ι):Recorded side [[]] w (fun x=>((x i).val:Word w))
  | constant (w:ℕ) (z:ℤ):Recorded side [[]] w (fun _=>(z:Word w))
  | add {l r w f g}:Recorded side l w f→Recorded side r w g→Recorded side (l++r) w (fun x=>f x+g x)
  | sub {l r w f g}:Recorded side l w f→Recorded side r w g→Recorded side (l++r) w (fun x=>f x-g x)
  | mul {l r w f g}:Recorded side l w f→Recorded side r w g→Recorded side (l++r) w (fun x=>f x*g x)
  | reciprocal {l w f g}:Recorded side l w f→(∀x,f x*g x=1)→Recorded side l w g
  | project {l w v f} (h:v≤w):Recorded side l w f→Recorded side l v (fun x=>narrow h (f x))
  | divide {l w a f}:Recorded side l (a+w) f→(∀x,2^a∣(f x).val)→
      Recorded side (l.map ((a,a+w)::·)) w (fun x=>publicShift w a (f x))

theorem plain {r w f} (g:Recorded side r w f):ProfileGate side (exponents r) w f:=by
  induction g with
  | input w i=>exact .input w i
  | constant w z=>exact .constant w z
  | add _ _ l r=>rw [appended];exact l.add r
  | sub _ _ l r=>rw [appended];exact l.sub r
  | mul _ _ l r=>rw [appended];exact l.mul r
  | reciprocal _ units l=>exact l.reciprocal units
  | project h _ l=>exact l.project h
  | divide _ legal l=>rw [prefixed];exact l.divide legal

theorem record {p w f} (g:ProfileGate side p w f):∃r,Recorded side r w f ∧ exponents r=p:=by
  induction g with
  | input w i=>exact ⟨[[]],.input w i,rfl⟩
  | constant w z=>exact ⟨[[]],.constant w z,rfl⟩
  | add _ _ l r | sub _ _ l r | mul _ _ l r=>
    obtain ⟨xs,left,hx⟩:=l
    obtain ⟨ys,right,hy⟩:=r
    refine ⟨xs++ys,?_,(appended xs ys).trans (congrArg₂ List.append hx hy)⟩
    first | exact left.add right | exact left.sub right | exact left.mul right
  | reciprocal _ units l=>obtain ⟨r,hr,hp⟩:=l;exact ⟨r,hr.reciprocal units,hp⟩
  | project h _ l=>obtain ⟨r,hr,hp⟩:=l;exact ⟨r,hr.project h,hp⟩
  | @divide p w a f _ legal l=>
    obtain ⟨r,hr,hp⟩:=l
    exact ⟨_,hr.divide legal,(prefixed r a w).trans (congrArg (List.map (a::·)) hp)⟩

theorem supplied {r w f} (g:Recorded side r w f):∀s∈r,∀e∈s,e.1+w≤e.2:=by
  induction g with
  | input _ _ | constant _ _=>intro s hs e he;rcases List.mem_singleton.mp hs with rfl;cases he
  | add _ _ l r | sub _ _ l r | mul _ _ l r=>
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact l s hs
    · exact r s hs
  | reciprocal _ _ l=>exact l
  | project h _ l=>intro s hs e he;exact (Nat.add_le_add_left h _).trans (l s hs e he)
  | @divide r w a f _ _ l=>
    intro s hs e he
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hs
    rcases List.mem_cons.mp he with h|h
    · subst e;exact le_rfl
    · exact (Nat.add_le_add_left (Nat.le_add_left w a) e.1).trans (l p hp e h)

theorem real_width {r w f B L} (g:Recorded side r w f)
    (charge:∃s∈exponents r,B≤depthOfSchedule s ∧ ∃e∈s,L≤e):
    ∃p∈r,B≤depthOfSchedule (p.map Prod.fst) ∧ ∃e∈p,L≤e.1 ∧ e.1+w≤e.2:=by
  obtain ⟨s,hs,hb,e,he,hl⟩:=charge
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hs
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
  exact ⟨p,hp,hb,v,hv,hl,supplied g p hp v hv⟩
end Paper7.FinitePrecision.QuotientNumerators
#print axioms Paper7.FinitePrecision.QuotientNumerators.record
#print axioms Paper7.FinitePrecision.QuotientNumerators.real_width
