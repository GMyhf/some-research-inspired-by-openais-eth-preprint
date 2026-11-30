import Paper7.WordMemoryPublicDyadic

/-! The bounded loop instructions visit dyadic half-widths in either
direction using only physically evaluated public tests. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

theorem reverse_coordinates (n : ℕ):(List.range n).map (fun i=>n-1-i)=(List.range n).reverse:=by
  apply List.ext_getElem
  · simp
  · intro i _ _;simp

def back (n : Term k) (body : Printer Z (k+1)):Printer Z k:=
  forBound n (withTerm ((n.up.minus (.constant 1)).minus index) (pull (dropBound k) body))

theorem backwards (n : Term k) (body : Printer Z (k+1)) (v : Fin k→ℕ):
    (back n body).text v=(List.range (n.eval v)).reverse.flatMap (fun i=>body.text (extend v i)):=by
  rw [back,repeated,←reverse_coordinates,List.flatMap_map]
  apply List.flatMap_congr;intro i _;rw [term_value]
  change body.text (extend (extend v i) _ ∘ dropBound k)=_;rw [drop_value]
  simp only [Term.minus,Term.eval,Bin.eval,Term.lifted,index_value]

def dyadicLoop (reverse : Bool) (n : Term k) (body : Printer Z (k+1)):Printer Z k:=
  let hit:=(dyadicTest index).select body empty
  if reverse then back n hit else forBound n hit

theorem list_guards (as_ : List ℕ) (f : ℕ→List Z):
    as_.flatMap (fun i=>if dyadic i then f i else [])=(as_.filter (fun i=>decide (dyadic i))).flatMap f:=by
  induction as_ with
  | nil=>rfl
  | cons a r ih=>by_cases h:dyadic a <;>simp [h,ih]

theorem dyadic_text (reverse : Bool) (n : Term k) (body : Printer Z (k+1)) (v : Fin k→ℕ):
    (dyadicLoop reverse n body).text v=
      (if reverse then (dyads (n.eval v)).reverse else dyads (n.eval v)).flatMap (fun i=>body.text (extend v i)):=by
  classical
  let f:=fun i=>body.text (extend v i)
  have per (i : ℕ):((dyadicTest (index:Term (k+1))).select body empty).text (extend v i)=if dyadic i then f i else []:=by
    rw [Test.selected];simp only [tested_width,index_value,empty];rfl
  cases reverse
  · rw [dyadicLoop,if_neg (by decide),repeated]
    change List.flatMap _ _=List.flatMap f ((List.range (n.eval v)).filter (fun i=>decide (dyadic i)))
    rw [←list_guards (List.range _) f];apply List.flatMap_congr;intro i _;exact per i
  · rw [dyadicLoop,if_pos (by decide),backwards]
    change List.flatMap _ _=List.flatMap _ (List.filter _ _).reverse
    rw [←List.filter_reverse,←list_guards _ f];apply List.flatMap_congr;intro i _;exact per i

theorem dyadic_layers (reverse : Bool) (n : Term k) (body : Printer Z (k+1)) (v : Fin k→ℕ) (bound:n.eval v=slots l):
    (dyadicLoop reverse n body).text v=
      (if reverse then (List.range l).reverse else List.range l).flatMap (fun d=>body.text (extend v (slots d))):=by
  rw [dyadic_text,bound,dyads_slots];cases reverse
  · simp only [Bool.false_eq_true,if_false,List.flatMap_map]
  · simp only [if_true,←List.map_reverse,List.flatMap_map]

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.dyadic_layers
