import Paper7.CircuitOracleCompactWordFlags
import Paper7.CircuitOracleCompactMarkNames

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Counter.MarkScan WordSimulation.MultiTape

def memory (xs : List Entry):=Streaming.sym false (pack xs)
theorem shifted (l xs : List Entry) (j h : ℕ):
    lane (memory (l++xs)) (l.length+j) h=lane (memory xs) j h:=by
  simp only [lane,memory,Streaming.sym,Int.natCast_nonneg,not_lt.mpr,if_false,Int.toNat_natCast,pack_append]
  rw [List.getElem?_append_right (by rw [pack_size];omega),pack_size]
  have eq:(l.length+j)*3+h-3*l.length=j*3+h:=by omega
  rw [eq]
def liveEntry (e : Entry):=(e.1==Mark.live)
theorem current (e : Entry) (more : List Entry):
    live (memory (e::more)) 0=liveEntry e ∧ lane (memory (e::more)) 0 2=e.2:=by
  cases e with | mk m b=>cases m <;>constructor <;>rfl

theorem seen (l xs : List Entry) (e : Entry):
    live (memory (l++e::xs)) l.length=liveEntry e ∧ lane (memory (l++e::xs)) l.length 2=e.2:=by
  have moved (h : ℕ):lane (memory (l++e::xs)) l.length h=lane (memory (e::xs)) 0 h:=by simpa only [Nat.add_zero] using shifted l (e::xs) 0 h
  unfold live;rw [moved 0,moved 1,moved 2];exact current e xs

theorem position (xs : List Entry) (p : ℕ) (hp:p<xs.length):
    live (memory xs) p=liveEntry xs[p] ∧ lane (memory xs) p 2=xs[p].2:=by
  have src:xs.take p++xs[p]::xs.drop (p+1)=xs:=by rw [List.getElem_cons_drop,List.take_append_drop]
  have hit:=seen (xs.take p) (xs.drop (p+1)) xs[p]
  simpa only [src,List.length_take,Nat.min_eq_left hp.le] using hit

theorem absent (xs : List Entry) (p : ℕ) (out:xs.length≤p):live (memory xs) p=false:=by
  unfold live lane memory Streaming.sym
  simp only [Int.natCast_nonneg,not_lt.mpr,if_false,Int.toNat_natCast,Nat.add_zero]
  rw [List.getElem?_eq_none (by rw [pack_size];omega)]
  rfl

theorem window (xs : List Entry) (p B : ℕ) (room:p+B≤xs.length):
    List.ofFn (digits (memory xs) p B)=((xs.drop p).take B).map Prod.snd:=by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map,List.length_take,List.length_drop];omega
  · intro i hi hg
    have h:i<B:=by simpa only [List.length_ofFn] using hi
    simpa only [digits,List.getElem_ofFn,List.getElem_map,List.getElem_take,List.getElem_drop] using (position xs (p+i) (by omega)).2
end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.window

