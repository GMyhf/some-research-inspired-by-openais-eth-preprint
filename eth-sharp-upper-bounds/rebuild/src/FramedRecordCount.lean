import RaggedRecordReader

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical.Loop

private theorem record_bank_empty (xs : List Word) :
    (serial xs).length=0 ↔ xs=[] := by
  cases xs with
  | nil => simp [serial,SharpUpper.Canonical.serial]
  | cons a l =>
    rw [serial_cons]
    simp [pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,CircuitLanguages.Fields.unary]

private theorem record_size (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  simp [pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,CircuitLanguages.Fields.unary]
  omega

private theorem list_le_serial (xs : List Word) : xs.length ≤ (serial xs).length := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [serial_cons,record_size]
    simp only [List.length_cons]
    omega

def serialCountState (xs : List Word) (i : Nat) : Word :=
  pair (serial (xs.drop i)) (tally (min i xs.length))

/-- The same actual CP74 machine reads a framed record list of unknown
record count and returns that count as unary. No precomputed length field. -/
theorem count_framed_records : Computes serial (fun xs=>tally xs.length) := by
  let N : List Word → Nat := fun xs=>xs.length+1
  let t := serialCountState
  have callback : Computes (fun z : Σ xs : List Word, Fin (N xs)=>false::t z.1 z.2.val)
      (fun z=>decide (z.2.val+1=N z.1)::t z.1 (z.2.val+1)) := by
    let I := Σ xs : List Word, Fin (N xs)
    let src : I → Word := fun z=>false::t z.1 z.2.val
    let rs : I → List Word := fun z=>z.1.drop z.2.val
    let acc : I → Word := fun z=>tally (min z.2.val z.1.length)
    have old : Prints src (fun z=>pair (serial (rs z)) (acc z)) := dropOne (fun _=>false) _
    have getTail : Prints src (fun z=>serial (rs z).tail) := by
      let head : I → Word := fun z=>(rs z).headD []
      let tail : I → Word := fun z=>serial (rs z).tail
      have pad : Prints src (fun z=>pair (head z) (tail z)) := by
        apply (old.first.ifEmpty (constant src (pair [] [])) old.first).congr
        intro z
        cases h : rs z with
        | nil => simp [h,head,tail,serial,SharpUpper.Canonical.serial]
        | cons a l =>
          have hp : (pair a (serial l)).length≠0 := by rw [record_size]; omega
          simp [h,head,tail,serial_cons,hp]
      exact pad.second
    have bound (z : I) : z.2.val≤z.1.length := by have h:=z.2.isLt; dsimp [N] at h; omega
    have stop (z : I) : (serial (rs z)).length=0 ↔ z.2.val=z.1.length := by
      rw [record_bank_empty]
      simp only [rs,List.drop_eq_nil_iff]
      exact ⟨fun h=>Nat.le_antisymm (bound z) h,fun h=>h.symm.le⟩
    have flag : Prints src (fun z=>[decide (z.2.val+1 = N z.1)]) := by
      apply (old.first.ifEmpty (constant src [true]) (constant src [false])).congr
      intro z
      have hf : (z.2.val+1=N z.1) ↔ z.2.val=z.1.length := by dsimp [N]; omega
      by_cases h : z.2.val=z.1.length <;> simp [stop,h,N]
    have nacc : Prints src (fun z=>tally (min (z.2.val+1) z.1.length)) := by
      apply (old.first.ifEmpty old.second (old.second.append (constant src [true]))).congr
      intro z
      by_cases h : z.2.val=z.1.length
      · simp [stop,h,acc]
      · have h1 : min z.2.val z.1.length = z.2.val := Nat.min_eq_left (bound z)
        have h2 : min (z.2.val+1) z.1.length = z.2.val+1 := Nat.min_eq_left (by have q:=bound z;omega)
        simp [stop,h,acc,h1,h2,tally,List.replicate_add]
    apply (flag.append (getTail.both nacc)).computes.congr
    intro z
    simp [t,serialCountState,rs,List.tail_drop]
  have cb (a : List Word) : N a≤(t a 0).length+1 := by
    have hl := list_le_serial a
    simp [N,t,serialCountState,record_size,tally]
    omega
  have sb (a : List Word) (j : Nat) (_ : j≤N a) :
      (t a j).length≤3*((t a 0).length+1) := by
    have drop := serial_drop_le a j
    have he := list_le_serial a
    simp only [t,serialCountState,record_size,tally,List.length_replicate,List.drop_zero,Nat.zero_min]
    have mn := Nat.min_le_right j a.length
    omega
  have loop := computes_trajectory N t (fun _=>Nat.zero_lt_succ _) (B:=3) (e:=1)
    (fun a=>by rw [pow_one]; have h:=cb a; omega)
    (fun a j hj=>by simpa only [pow_one] using sb a j hj) callback
  have prep : Prints serial (fun xs=>t xs 0) := ((copy serial).both (constant serial [])).congr
    (fun a=>by simp [t,serialCountState,tally])
  have finish : Prints (fun a=>t a (N a)) (fun a=>tally a.length) := by
    apply Prints.second (a:=fun _=>[])
    apply (copy (fun a=>t a (N a))).congr
    intro a
    have skip : a.drop (N a)=[] := List.drop_eq_nil_iff.mpr (Nat.le_succ _)
    simp [t,serialCountState,N,skip,serial,SharpUpper.Canonical.serial]
  exact prep.computes.then_ (loop.then_ finish.computes)

#print axioms count_framed_records
end
end SharpETH.Fixed.Producer

