import Paper7.WordMemoryPublicSortWriter
import Paper7.WordMemoryInputCircuit

/-! The only external coordinate is the number of genuine clock slots.
The finite printer finds the unique padded dyadic width, and may also
recover the bitonic depth by counting its physically emitted levels. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open PackedLog MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

theorem one_at (n j : ℕ) (below:j<n) (f : ℕ→List Z):
    (List.range n).flatMap (fun i=>if i=j then f i else [])=f j:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    by_cases eq:n=j
    · subst n;have no:(List.range j).flatMap (fun i=>if i=j then f i else [])=[]:=by
        apply List.flatMap_eq_nil_iff.mpr;intro t h;exact if_neg (Nat.ne_of_lt (List.mem_range.mp h))
      simp [no]
    · rw [if_neg eq,List.append_nil];exact ih (by omega)

def paddedWith (clock : Term k) (body : Printer Z (k+1)):Printer Z k:=
  let lo:=clock.plus (.constant 2)
  forBound (twice lo) (ifLE lo.up index ((dyadicTest index).select body empty) empty)

theorem padded_text (clock : Term k) (body : Printer Z (k+1)) (v : Fin k→ℕ):
    (paddedWith clock body).text v=body.text (extend v (slots (depth (clock.eval v)))):=by
  classical
  let n:=clock.eval v;let W:=slots (depth n)
  have lo:n+2≤W:=by simpa only [W,slots_pow,depth] using (Nat.le_pow_clog (by decide : 1<2) (n+2))
  have hi:W<2*(n+2):=(padded_size n).2
  have power:dyadic W:=dyadic_slots _
  rw [paddedWith,repeated,←one_at (2*(n+2)) W hi (fun i=>body.text (extend v i))]
  change (List.range ((n+2)+(n+2))).flatMap _=_
  rw [show n+2+(n+2)=2*(n+2) by omega];apply List.flatMap_congr;intro i h
  have ilt:=List.mem_range.mp h
  rw [le_test];simp only [Term.lifted,index_value,Term.plus,Term.eval,Bin.eval]
  by_cases low:n+2≤ i
  · rw [if_pos low,Test.selected];simp only [tested_width,index_value,empty]
    by_cases d:dyadic i
    · have eq:=unique_scale d power low ilt lo hi;rw [if_pos d,if_pos eq]
    · rw [if_neg d,if_neg (by intro eq;exact d (eq ▸ power))]
  · rw [if_neg low,if_neg (by omega)];rfl

def dimensions (clock : Term k) (body : Printer Z (k+2)):Printer Z k:=
  paddedWith clock (Counted.withLength (dyadicLoop false index (letter ())) body)

theorem measured_dimensions (clock : Term k) (body : Printer Z (k+2)) (v : Fin k→ℕ):
    (dimensions clock body).text v=let l:=depth (clock.eval v);body.text (extend (extend v (slots l)) l):=by
  let l:=depth (clock.eval v);let v':=extend v (slots l)
  rw [dimensions,padded_text]
  change body.text (extend v' ((dyadicLoop false index (letter ())).text v').length)=body.text (extend v' l)
  rw [dyadic_layers _ _ _ _ (index_value v (slots l))]
  simp [letter,List.length_flatMap,l]

def clockProgram (H : Writer Z) (n : Term k):Printer Z k:=paddedWith n (sortWriter H (.constant 0) index)
theorem clock_written {H : Writer Z} {encode : Event→List Z} (good:Meaning H encode) (n : Term k) (v : Fin k→ℕ):
    (clockProgram H n).text v=(trace (sort (depth (n.eval v))) 0).flatMap encode:=by
  rw [clockProgram,padded_text,sort_written good _ _ _ (index_value ..)];rfl

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.clock_written
