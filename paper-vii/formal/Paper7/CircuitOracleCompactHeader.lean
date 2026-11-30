import Paper7.CircuitOracleCompactDictionary

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Gates Counter.MarkScan WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Preparation.ResidueVerdict

def FirstZero (m : ℤ→Bool) (B : ℕ):Prop:=(∀i<B,lane m i 2=true) ∧ lane m B 2=false
def headerTest (B : Term k):Formula k:=
  Formula.binary (· && ·) (every B (readLane (index_ k) 2)) (Formula.same false (readLane B 2))
theorem header_iff (B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (headerTest B).value v m=true↔FirstZero m (B.eval v):=by
  simp only [headerTest,FirstZero,Formula.binary_value,Bool.and_eq_true,every_iff,read,Formula.same_value,decide_eq_true_eq,
    index_,Term.eval,extend,Fin.lastCases_last]
theorem header_safe (B : Term k) (v : Fin k→ℕ) (K : ℕ) (room:B.eval v*3+2<K):(headerTest B).safe v K:=by
  constructor
  · apply every_safe;intro j hj;apply read_safe;simp only [index_,Term.eval,extend,Fin.lastCases_last];omega
  · exact same_safe _ _ _ _ (read_safe _ _ _ _ room)
theorem unique_width (m : ℤ→Bool) {A B : ℕ} (ha:FirstZero m A) (hb:FirstZero m B):A=B:=by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact Bool.noConfusion (ha.2.symm.trans (hb.1 _ lt))
  · exact Bool.noConfusion (hb.2.symm.trans (ha.1 _ gt))

theorem raw_width (C : Circuit w):FirstZero (memory (entries C)) (CircuitEncoding.Code.width w C.gates):=by
  let B:=CircuitEncoding.Code.width w C.gates
  let xs:=entries C
  let tail:=CircuitEncoding.Code.field B w++(CircuitEncoding.Code.field B C.gates++
    (File.records B C.table++CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)))
  have file:xs.map Prod.snd=List.replicate B true++false::tail:=by
    simpa only [File.write,Fields.unary,List.append_assoc,List.singleton_append] using original_bytes C
  have length_:B+1≤xs.length:=by have len:=congrArg List.length file;simp only [List.length_map,List.length_append,List.length_replicate,List.length_cons] at len;omega
  have value (i : ℕ) (hi:i≤B):lane (memory xs) i 2=if i<B then true else false:=by
    have lo:i<xs.length:=by omega
    have eq:=congrArg (fun ys : List Bool=>ys[i]?) file
    dsimp only at eq
    rw [List.getElem?_map,List.getElem?_eq_getElem lo,Option.map_some] at eq
    rw [(position xs i lo).2]
    by_cases small:i<B
    · rw [if_pos small];apply Option.some.inj
      simpa [List.getElem?_append_left (by simpa using small : i<(List.replicate B true).length),small] using eq
    · have id:i=B:=by omega
      subst i
      rw [if_neg (Nat.lt_irrefl _)]
      apply Option.some.inj
      simpa [List.getElem?_append_right (show (List.replicate B true).length≤B by simp)] using eq
  exact ⟨fun j hj=>(value j hj.le).trans (if_pos hj),(value B le_rfl).trans (if_neg (Nat.lt_irrefl _))⟩

def autoFirst (N p : Term k):Formula k:=.any (N.plus (.constant 1))
  (Formula.binary (· && ·) (headerTest (index_ k)) (first p.up (index_ k)))
theorem detected (N p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (B : ℕ) (typed:FirstZero m B) (fits:B≤N.eval v):
    (autoFirst N p).value v m=flag m B (p.eval v):=by
  apply Bool.eq_iff_iff.mpr
  simp only [autoFirst,Formula.any_value,List.any_eq_true,List.mem_range,Term.plus,Term.eval,Bin.eval,Formula.binary_value,Bool.and_eq_true,
    header_iff,first_iff,index_,Term.eval,extend,Fin.lastCases_last,Term.lifted,flag_iff]
  exact ⟨fun ⟨i,_,h,ok⟩=>(unique_width m h typed) ▸ ok,fun good=>⟨B,by omega,typed,good⟩⟩
theorem auto_safe (N p : Term k) (v : Fin k→ℕ) (K : ℕ) (src:(p.eval v+N.eval v+1)*3+2≤K) (header:(N.eval v+1+N.eval v)*3+2≤K):
    (autoFirst N p).safe v K:=by
  apply (Formula.any_safe ..).mpr;intro j hj
  change j<N.eval v+1 at hj
  have idx:(index_ k).eval (extend v j)=j:=by simp [index_,Term.eval,extend]
  constructor
  · apply header_safe;rw [idx];omega
  · apply first_safe <;>simp only [Term.lifted,idx] <;>omega

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.detected
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.raw_width



