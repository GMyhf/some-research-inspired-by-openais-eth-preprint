import Paper7.MainLayoutAverage
import Mathlib.Logic.Equiv.Prod

/-! Deterministic conditional-expectation selection for an explicit sum of
small-scope finite tables. Every conditional term enumerates assignments to
its own scope, including under a partial fixing. -/

namespace Paper7.MainConditional
open scoped BigOperators
open MainAverage

variable {X Y K J H:Type} [Fintype X] [Fintype Y] [Fintype K]
variable [Fintype J] [DecidableEq J] [Fintype H] [Nonempty K]

theorem mean_equiv (e:X≃Y) (w:Y→ℚ) : mean (fun x => w (e x))=mean w := by
  unfold mean
  rw [e.sum_comp,Fintype.card_congr e]

theorem mean_prod (w:X×Y→ℚ) :
    mean w=mean (fun x => mean (fun y => w (x,y))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div]
  ring

theorem mean_refresh (lens:Lens X K) (w:X→ℚ) :
    mean (fun k => mean (fun x => w (lens.put x k)))=mean w := by
  let exchange : (K×X)≃(K×X) := {
    toFun := fun p => (lens.get p.2,lens.put p.2 p.1)
    invFun := fun p => (lens.get p.2,lens.put p.2 p.1)
    left_inv := fun ⟨k,x⟩ => by simp [lens.get_put,lens.put_put,lens.put_get]
    right_inv := fun ⟨k,x⟩ => by simp [lens.get_put,lens.put_put,lens.put_get] }
  rw [←mean_prod (fun p : K×X => w (lens.put p.2 p.1))]
  change mean (fun p => (fun q:K×X => w q.2) (exchange p))=_
  rw [mean_equiv exchange (fun q:K×X => w q.2),mean_prod]
  exact mean_const (Ω := K) (mean w)

structure Term (J K:Type) where
  scope : Finset J
  eval : (scope→K)→ℚ

abbrev State (J K:Type) := J→Option K

def overlay (p:State J K) (S:Finset J) (a:S→K) (j:S) : K := (p j.val).getD (a j)

noncomputable def Term.conditional (z:Term J K) (p:State J K) : ℚ :=
  mean (fun a => z.eval (overlay p z.scope a))

omit [Fintype J] in
theorem Term.step (z:Term J K) (p:State J K) (i:J) (free:p i=none) :
    mean (fun k => z.conditional (Function.update p i (some k)))=z.conditional p := by
  classical
  by_cases belongs:i∈z.scope
  · let marked : z.scope := ⟨i,belongs⟩
    let ell : Lens (z.scope→K) K := Lens.key marked
    have eq (k:K) (a:z.scope→K) :
        overlay (Function.update p i (some k)) z.scope a = overlay p z.scope (ell.put a k) := by
      funext j
      by_cases h:j=marked
      · subst j; simp [overlay,ell,Lens.key,marked,free]
      · have ne:j.val≠i := fun e => h (Subtype.ext e)
        simp [overlay,ell,Lens.key,Function.update_of_ne h,Function.update_of_ne ne]
    simpa only [Term.conditional,eq] using mean_refresh ell (fun a => z.eval (overlay p z.scope a))
  · have eq (k:K) (a:z.scope→K) :
        overlay (Function.update p i (some k)) z.scope a=overlay p z.scope a := by
      funext j
      have ne:j.val≠i := fun e => belongs (e ▸ j.property)
      simp [overlay,Function.update_of_ne ne]
    simp only [Term.conditional,eq,mean_const]

omit [Nonempty K] in
theorem Term.initial (z:Term J K) [Inhabited K] :
    z.conditional (fun _ => none)=mean (fun a:J→K => z.eval (fun j => a j.val)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun j => j∈z.scope) (fun _ => K)
  let g : ((z.scope→K)×({j:J // j∉z.scope}→K))→ℚ := fun pair => z.eval pair.1
  have eq : mean (fun a:J→K => z.eval (fun j => a j.val))=mean g := mean_equiv e g
  rw [eq,mean_prod]
  have nil_overlay (a:z.scope→K) : overlay (fun _ => none) z.scope a=a := rfl
  simp [Term.conditional,nil_overlay,g,mean_const]

omit [Fintype J] in
theorem Term.complete (z:Term J K) (x:J→K) :
    z.conditional (fun j => some (x j))=z.eval (fun j => x j.val) := by
  have fixed_overlay (a:z.scope→K) : overlay (fun j => some (x j)) z.scope a = fun j => x j.val := rfl
  simp [Term.conditional,fixed_overlay,mean_const]

noncomputable def cost (terms:H→Term J K) (p:State J K) : ℚ := ∑e,(terms e).conditional p

omit [Fintype J] in
theorem cost_step (terms:H→Term J K) (p:State J K) (i:J) (free:p i=none) :
    mean (fun k => cost terms (Function.update p i (some k)))=cost terms p := by
  simp only [cost,mean_sum,Term.step _ _ _ free]

def least (s:K→ℚ) (d:K) : List K→K
  | [] => d
  | k::ks => let best := least s d ks; if s k≤s best then k else best

omit [Fintype K] [Nonempty K] in
theorem least_le (s:K→ℚ) (d:K) (xs:List K) (i:K) (hit:i∈xs) :
    s (least s d xs)≤s i := by
  induction xs with
  | nil => simp at hit
  | cons k ks ih =>
    simp only [least]
    rcases List.mem_cons.mp hit with rfl | right
    · split <;> grind
    · have h := ih right
      split <;> grind

variable [DecidableEq K]

def complete (pool:List K) (d:K) (fee:State J K→ℚ) : List J→State J K→State J K
  | [],p => p
  | j::js,p =>
    if p j=none then
      let best := least (fun k => fee (Function.update p j (some k))) d pool
      complete pool d fee js (Function.update p j (some best))
    else complete pool d fee js p

omit [Fintype K] [Nonempty K] [Fintype J] in
theorem complete_keeps (pool:List K) (d:K) (fee:State J K→ℚ) (js:List J) (p:State J K)
    (i:J) (k:K) (hi:p i=some k) : complete pool d fee js p i=some k := by
  induction js generalizing p with
  | nil => exact hi
  | cons j js ih =>
    simp only [complete]
    split
    next free =>
      have ne : i≠j := fun e => by subst i; rw [free] at hi; contradiction
      apply ih
      rwa [Function.update_of_ne ne]
    next => exact ih _ hi

omit [Fintype K] [Nonempty K] [Fintype J] in
theorem complete_fills (pool:List K) (d:K) (fee:State J K→ℚ) (js:List J) (p:State J K)
    (i:J) (mem:i∈js) : ∃k,complete pool d fee js p i=some k := by
  induction js generalizing p with
  | nil => simp at mem
  | cons j js ih =>
    rcases List.mem_cons.mp mem with rfl|hi
    · simp only [complete]
      split
      next _ => exact ⟨_,complete_keeps _ _ _ _ _ _ _ (Function.update_self ..)⟩
      next used =>
        obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp used
        exact ⟨k,complete_keeps _ _ _ _ _ _ _ hk⟩
    · simp only [complete]
      split <;> exact ih _ hi

omit [Fintype J] in
theorem complete_le (terms:H→Term J K) (pool:List K) (all:∀k,k∈pool) (d:K)
    (js:List J) (p:State J K) : cost terms (complete pool d (cost terms) js p)≤cost terms p := by
  induction js generalizing p with
  | nil => exact le_rfl
  | cons j js ih =>
    simp only [complete]
    split
    next free =>
      apply (ih _).trans
      let s (k:K) := cost terms (Function.update p j (some k))
      obtain ⟨c,hc⟩ := exists_le_mean s
      have good := least_le s d pool c (all c)
      change s (least s d pool)≤_
      exact good.trans (hc.trans_eq (cost_step terms p j free))
    next => exact ih p

end Paper7.MainConditional

#print axioms Paper7.MainConditional.Term.step
#print axioms Paper7.MainConditional.complete_le
