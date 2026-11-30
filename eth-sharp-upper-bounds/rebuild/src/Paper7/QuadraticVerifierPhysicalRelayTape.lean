import Paper7.QuadraticVerifierPhysicalRelayLoader

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
open WordSimulation.MultiTape CircuitLanguages

theorem extracted_cons (i : Fin 3) (e : Event) (xs : List Event):extract i (e::xs)=if port e=i then value e::extract i xs else extract i xs:=by
  by_cases h:port e=i <;>simp [extract,h]

theorem extracted (xs : List Event):
    extract 0 xs=List.replicate (inputs xs) true ∧ extract 1 xs=List.replicate (rank xs) true ∧ extract 2 xs=payload xs:=by
  induction xs with
  | nil=>decide
  | cons e xs ih=>
    obtain ⟨u,v,w⟩:=ih
    simp only [extracted_cons,u,v,w]
    cases e <;>simp [port,value,inputs,rank,payload,List.replicate_succ]

theorem encoded_unary (a : ℕ) (z : ℤ):NativeBinary.memory (List.replicate a true) z=UnaryLoader.bit a z:=by
  by_cases yes:0≤z ∧ z<(a:ℤ)
  · have sm:z.toNat<a:=by omega
    simp [NativeBinary.memory,Streaming.sym,UnaryLoader.bit,yes,show ¬z<0 by omega,sm]
  · rw [NativeBinary.memory_blank _ _ (by simp;omega)];simp [UnaryLoader.bit,yes]

theorem port0 (xs : List Event) (z : ℤ):contents xs 0 z=UnaryLoader.bit (inputs xs) z:=by
  rw [contents,(extracted xs).1,encoded_unary]
theorem port1 (xs : List Event) (z : ℤ):contents xs 1 z=UnaryLoader.bit (rank xs) z:=by
  rw [contents,(extracted xs).2.1,encoded_unary]
theorem port2 (xs : List Event):contents xs 2=NativeBinary.memory (payload xs):=by rw [contents,(extracted xs).2.2]

theorem appended (i : Fin 3) (xs : List Event) (e : Event):extract i (xs++[e])=
    if i=port e then extract i xs++[value e] else extract i xs:=by
  by_cases h:i=port e <;>simp [extract,List.filterMap_append,h,eq_comm]
theorem ahead (xs : List Event) (e : Event) (i : Fin 3):positions (xs++[e]) i=positions xs i+(if i=port e then 1 else 0):=by
  by_cases h:i=port e <;>simp [positions,appended,h]
theorem updated (xs : List Event) (e : Event):written (contents xs) (positions xs) (some e)=contents (xs++[e]):=by
  funext i z
  rw [contents,appended];by_cases h:i=port e
  · rw [if_pos h];change _=Streaming.sym false _ z
    rw [Streaming.sym_snoc];simp [written,h,positions,contents,NativeBinary.memory]
  · simp [written,h,contents]

theorem present (xs : List Event) (t : ℕ) (b : Bool) (hit:(binary xs)[t]?=some b):occupied xs t=true ∧ signal xs t=b:=by
  by_cases small:t<(binary xs).length
  · rw [List.getElem?_eq_getElem small] at hit
    have eq:=Option.some.inj hit
    simp [occupied,signal,Relativized.RawWriter.sourceCell,Fields.word,small,eq]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt small)] at hit;contradiction

theorem readings (xs ys : List Event) (e : Event):let j:=2*xs.length
    (occupied (xs++e::ys) j=true ∧ signal (xs++e::ys) j=first e) ∧
    (occupied (xs++e::ys) (j+1:ℕ)=true ∧ signal (xs++e::ys) (j+1:ℕ)=second e):=by
  have wire:binary (xs++e::ys)=binary xs++first e::second e::binary ys:=by
    simp [binary,List.flatMap_append,bits]
  have len:2*xs.length=(binary xs).length:=(size xs).symm
  constructor
  · apply present;rw [wire,len,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  · apply present;rw [wire,len,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl

theorem eof (xs : List Event):occupied xs (2*xs.length:ℕ)=false:=by simp [occupied,Relativized.RawWriter.sourceCell,Fields.word,size]
theorem bof (xs : List Event):occupied xs (-1)=false:=by simp [occupied,Relativized.RawWriter.sourceCell]

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader.readings

