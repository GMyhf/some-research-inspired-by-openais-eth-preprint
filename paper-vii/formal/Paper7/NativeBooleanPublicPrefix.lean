import Paper7.NativeBooleanPreload
import Paper7.NativeBooleanBankSources

/-! Specialize the actual public bit-file prefix without introducing
new free inputs. A concrete native prelude recreates precisely the
original declared register prefix from constants and the old suffix. -/
namespace Paper7.NativeBoolean.Specialize

def inputBits (pre : List Bool) (x : Fin n→Bool) : Fin (pre.length+n)→Bool:=Fin.append pre.get x

def inputSource (pre : List Bool) (n i : ℕ) : Literal n:=
  if h:i<pre.length then .inl (pre.get ⟨i,h⟩)
  else if h:i-pre.length<n then .inr ⟨i-pre.length,h⟩ else .inl false

def source (pre : List Bool) (n : ℕ) : Option ℕ→Literal n
  | none=>.inl false
  | some i=>inputSource pre n i

def sources (pre : List Bool) (n : ℕ):=(bankSources 0 (pre.length+n)).map (source pre n)

theorem sources_length (pre : List Bool) (n : ℕ) : (sources pre n).length=18*(pre.length+n+1):=by
  simp only [sources,List.length_map,bank_sources_length]

theorem input_source_value {R : Type} [Ring R] (pre : List Bool) (x : Fin n→Bool) (i : Fin (pre.length+n)) :
    literalValue (R:=R) x (inputSource pre n i.val)=bit (inputBits pre x i):=by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Fin.coe_castAdd,inputSource,dif_pos j.isLt,literalValue,inputBits,Fin.append_left]
  · intro j
    have outside : ¬pre.length+j.val<pre.length:=by omega
    simp only [inputSource,dif_neg outside,Fin.coe_natAdd,Nat.add_sub_cancel_left,dif_pos j.isLt,literalValue,inputBits,Fin.append_right]

theorem source_value {R : Type} [Ring R] (pre : List Bool) (x : Fin n→Bool) (i : Fin (sources pre n).length) :
    literalValue (R:=R) x ((sources pre n).get i)=bankWord (pre.length+n) (inputBits pre x) i.val:=by
  have bound : i.val<18*(pre.length+n+1):=by rw [←sources_length pre n];exact i.isLt
  have index : (sources pre n).get i=source pre n (sourceAt 0 i.val):=by
    have h:=bank_sources_at 0 (pre.length+n) i.val bound
    have low : i.val<(bankSources 0 (pre.length+n)).length:=by rw [bank_sources_length];exact bound
    rw [List.getElem?_eq_getElem low] at h
    simp only [sources,List.get_eq_getElem,List.getElem_map]
    exact congrArg (source pre n) (Option.some.inj h)
  rw [index]
  by_cases low : i.val<18
  · simp only [sourceAt,if_pos low,source,literalValue,bit,Bool.false_eq_true,if_false,bankWord]
  · have inside : i.val/18-1<pre.length+n:=by omega
    simp only [sourceAt,if_neg low,Nat.zero_add,source,bankWord,dif_pos inside]
    exact input_source_value pre x ⟨i.val/18-1,inside⟩

def prelude (pre : List Bool) (n : ℕ):=code n 0 (sources pre n)

theorem prelude_length (pre : List Bool) (n : ℕ) : (prelude pre n).length=18*(pre.length+n+1):=by
  rw [prelude,code_length,sources_length]

theorem prelude_prefix {R : Type} [Ring R] (pre : List Bool) (x : Fin n→Bool) :
    Prefix (18*(pre.length+n+1)) (run (prelude pre n) (initial (R:=R) (inputPorts n) x))
      (initial (inputPorts (pre.length+n)) (inputBits pre x)):=by
  intro i hi
  let B:=18*(pre.length+n+1)
  have bound : B-1-i<B:=by dsimp [B];omega
  let j:Fin (sources pre n).length:=⟨B-1-i,by rw [sources_length];exact bound⟩
  have h:=code_value n 0 (sources pre n) x (initial (R:=R) (inputPorts n) x) (fun _=>by rw [Nat.zero_add]) j
  rw [source_value] at h
  have reverse : (sources pre n).length-1-j.val=i:=by dsimp [j,B];rw [sources_length];omega
  rw [reverse] at h
  have original:=bank_reverse (R:=R) (pre.length+n) (inputBits pre x) j.val bound
  have reverse' : 18*(pre.length+n+1)-1-j.val=i:=by dsimp [j,B];omega
  rw [reverse'] at original
  exact h.trans original.symm

def specialized (pre : List Bool) (n : ℕ) (ops : List Op):=prelude pre n++ops

theorem specialized_valid (pre : List Bool) (n : ℕ) (ops : List Op)
    (valid : Valid (18*(pre.length+n+1)) ops) : Valid (18*(n+1)) (specialized pre n ops):=by
  apply valid_append
  · simpa only [prelude,Nat.add_zero] using code_valid n 0 (sources pre n)
  · apply valid_mono ops _ _ (by rw [prelude_length];omega) valid

theorem specialized_value {R : Type} [Ring R] (pre : List Bool) (n : ℕ) (ops : List Op)
    (valid : Valid (18*(pre.length+n+1)) ops) (x : Fin n→Bool) :
    run (specialized pre n ops) (initial (R:=R) (inputPorts n) x) 0=
      run ops (initial (inputPorts (pre.length+n)) (inputBits pre x)) 0 := by
  rw [specialized,run_append]
  exact run_prefix _ ops _ _ valid (prelude_prefix pre x) 0 (by omega)

#print axioms specialized_valid
#print axioms specialized_value
end Paper7.NativeBoolean.Specialize
