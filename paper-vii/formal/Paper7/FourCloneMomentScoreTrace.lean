import Paper7.FourCloneMomentScoreWords

/-! Count the actual conditional search. The instrumented score
traverses each term's support assignments. The trial and prefix
loops count both compared scores and return the same deterministic
winner and the same final public seed. -/
noncomputable section
namespace Paper7.FourCloneMoment.Conditional
open scoped Classical BigOperators
variable {n q h:ℕ}
def total {A:Type} (xs:List A) (read:A→ℤ×ℕ):ℤ×ℕ:=
  match xs with
  | []=>(0,1)
  | a::rest=>let u:=read a;let r:=total rest read;(u.1+r.1,u.2+r.2+1)
theorem total_value {A:Type} (xs:List A) (read:A→ℤ×ℕ):(total xs read).1=(xs.map (fun i=>(read i).1)).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [total,ih]
theorem total_price {A:Type} (xs:List A) (read:A→ℤ×ℕ) (B:ℕ) (limit:∀i,(read i).2≤B):
    (total xs read).2≤1+xs.length*(B+1):=by
  induction xs with
  | nil=>simp [total]
  | cons a xs ih=>change (read a).2+(total xs read).2+1≤1+(xs.length+1)*(B+1);have h:=limit a;nlinarith
def termFile (x:Seed n q) (t:Term n q h):ℤ×ℕ:=
  let ls:=(Finset.univ:Finset (t.used→Fin q)).toList
  let w:=total ls (fun v=>(t.value (fill x t v),1))
  ((q:ℤ)^(h-t.used.card)*w.1,w.2+h+2)
theorem term_value (x:Seed n q) (t:Term n q h):(termFile x t).1=term x t:=by
  change (q:ℤ)^(h-t.used.card)*(total (Finset.univ:Finset (t.used→Fin q)).toList (fun v=>(t.value (fill x t v),1))).1=_
  rw [total_value,Finset.sum_map_toList];rfl
theorem term_price (p:0<q) (x:Seed n q) (t:Term n q h):(termFile x t).2≤3+h+2*q^h:=by
  let ls:=(Finset.univ:Finset (t.used→Fin q)).toList
  have len:ls.length≤q^h:=(by simpa only [ls,Finset.length_toList,Finset.card_univ] using local_visits t p)
  have inner:=total_price ls (fun v=>(t.value (fill x t v),1)) 1 (fun _=>le_rfl)
  change (total ls _).2+h+2≤_;omega
def scoreFile (T:List (Term n q h)) (x:Seed n q):=total T (termFile x)
theorem score_value (T:List (Term n q h)) (x:Seed n q):(scoreFile T x).1=score T x:=by
  unfold scoreFile score;rw [total_value];simp_rw [term_value]
def scoreCost (q h T:ℕ):=1+T*(4+h+2*q^h)
theorem score_price (p:0<q) (T:List (Term n q h)) (x:Seed n q):(scoreFile T x).2≤scoreCost q h T.length:=by
  apply (total_price T _ _ (term_price p x)).trans_eq;unfold scoreCost;congr 2;omega
def trials (T:List (Term n q h)) (x:Seed n q) (j:Fin n) (old:Fin q):List (Fin q)→Fin q×ℕ
  | []=>(old,1)
  | c::cs=>let a:=scoreFile T (set_ x j c);let b:=scoreFile T (set_ x j old)
            let r:=trials T x j (if a.1<b.1 then c else old) cs;(r.1,a.2+b.2+1+r.2)
theorem trial_values (T:List (Term n q h)) (x:Seed n q) (j:Fin n) (ls:List (Fin q)) (old:Fin q):
    (trials T x j old ls).1=ls.foldl (fun y c=>if score T (set_ x j c)<score T (set_ x j y) then c else y) old:=by
  induction ls generalizing old with
  | nil=>rfl
  | cons c cs ih=>simp only [trials,score_value,List.foldl_cons,ih]
theorem trials_price (p:0<q) (T:List (Term n q h)) (x:Seed n q) (j:Fin n) (ls:List (Fin q)) (old:Fin q):
    (trials T x j old ls).2≤1+ls.length*(2*scoreCost q h T.length+1):=by
  induction ls generalizing old with
  | nil=>simp [trials]
  | cons c cs ih=>
    let a:=scoreFile T (set_ x j c);let b:=scoreFile T (set_ x j old)
    have r:=ih (if a.1<b.1 then c else old)
    have ap:a.2≤scoreCost q h T.length:=score_price p T _;have bp:b.2≤scoreCost q h T.length:=score_price p T _
    change a.2+b.2+1+_≤1+(cs.length+1)*_;nlinarith only [r,ap,bp]
def fixes (p:0<q) (T:List (Term n q h)) (x:Seed n q):List (Fin n)→Seed n q×ℕ
  | []=>(x,1)
  | j::js=>let w:=trials T x j ⟨0,p⟩ (List.finRange q)
            let found:=(x j).isSome
            let r:=fixes p T (if found then x else set_ x j w.1) js
            (r.1,r.2+1+if found then 0 else w.2)
theorem final_value (p:0<q) (T:List (Term n q h)) (x:Seed n q) (ls:List (Fin n)):(fixes p T x ls).1=finish T p x ls:=by
  induction ls generalizing x with
  | nil=>rfl
  | cons c cs ih=>simp only [fixes,trial_values,ih,finish,List.foldl_cons,fix_,best]
def searchCharge (n q h terms:ℕ):=1+n*(2+q*(2*scoreCost q h terms+1))
theorem final_price (p:0<q) (T:List (Term n q h)) (x:Seed n q) (ls:List (Fin n)):
    (fixes p T x ls).2≤searchCharge ls.length q h T.length:=by
  induction ls generalizing x with
  | nil=>simp [fixes,searchCharge]
  | cons j js ih=>
    let w:=trials T x j ⟨0,p⟩ (List.finRange q);let y:=if (x j).isSome then x else set_ x j w.1
    have rec_:=ih y;have hw:w.2≤1+q*(2*scoreCost q h T.length+1):=by simpa only [List.length_finRange] using trials_price p T x j (List.finRange q) ⟨0,p⟩
    change (fixes p T y js).2+1+(if (x j).isSome then 0 else w.2)≤_
    unfold searchCharge at rec_ ⊢;rw [List.length_cons];split <;>nlinarith only [hw,rec_]
end Paper7.FourCloneMoment.Conditional
#print axioms Paper7.FourCloneMoment.Conditional.final_value
#print axioms Paper7.FourCloneMoment.Conditional.final_price
