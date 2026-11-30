import Paper7.CircuitOracleCompactOverlay

namespace Paper7.CircuitLanguages.Relativized.Overlay
open WordSimulation.MultiTape Preparation Preparation.FamilyFile.Home

theorem pad_data (xs : List Bool) (n j : ℕ):((xs++List.replicate n false)[j]?).getD false=(xs[j]?).getD false:=by
  by_cases low:j<xs.length
  · rw [List.getElem?_append_left low]
  · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega:j≥xs.length),List.getElem?_replicate]
    split <;>rfl

theorem output (C : Config q k 2) (src dst : Fin k) (xs : List Bool) (n : ℕ) (le:xs.length≤n)
    (source:C.tape src=clean xs) (dest:C.tape dst=clean (List.replicate n false)):
    (frame C src dst n).tape dst=clean (xs++List.replicate (n-xs.length) false):=by
  let ys:=xs++List.replicate (n-xs.length) false
  have length_:ys.length=n:=by simp only [ys,List.length_append,List.length_replicate];omega
  funext z b
  by_cases neg:z<0
  · change (if dst=dst ∧ b=0 ∧ 0≤z ∧ z<(n:ℤ) then _ else _)=_
    rw [if_neg (by omega),dest,absent _ z (Or.inl neg),absent _ z (Or.inl neg)]
  · obtain ⟨j,eq⟩:=Int.eq_ofNat_of_zero_le (by omega:0≤z)
    subst z
    fin_cases b
    · by_cases low:j<n
      · change (if dst=dst ∧ (0:Fin 2)=0 ∧ 0≤(j:ℤ) ∧ (j:ℤ)<n then _ else _)=_
        rw [if_pos (by simp [low]),source]
        change RawWriter.sourceCell (Fields.word xs) (j:ℤ) 0=RawWriter.sourceCell (Fields.word ys) (j:ℤ) 0
        rw [WitnessSlice.cell,WitnessSlice.cell];exact (pad_data ..).symm
      · change (if dst=dst ∧ (0:Fin 2)=0 ∧ 0≤(j:ℤ) ∧ (j:ℤ)<n then _ else _)=clean ys (j:ℤ) 0
        rw [if_neg (by omega),dest,absent _ _ (Or.inr (by simp;omega)),absent ys _ (Or.inr (by rw [length_];omega))]
    · change (if dst=dst ∧ (1:Fin 2)=0 ∧ 0≤(j:ℤ) ∧ (j:ℤ)<n then _ else _)=clean ys (j:ℤ) 1
      rw [if_neg (by intro h;exact (by decide : (1:Fin 2)≠0) h.2.1),dest]
      simp [clean,RawWriter.sourceCell,Fields.word,length_]

theorem executed (C : Config q k 2) (src dst : Fin k) (sep:src≠dst) (xs : List Bool) (n : ℕ)
    (le:xs.length≤n) (a:C.head src=0) (b:C.head dst=0)
    (source:C.tape src=clean xs) (dest:C.tape dst=clean (List.replicate n false)):
    let S:=run (worker src dst) (Sequential.transfer (fun _ : Fin 1=>false) C) n
    (worker src dst).table[code (read S)]=none ∧ S.head dst=n ∧ S.tape dst=clean (xs++List.replicate (n-xs.length) false):=by
  have occupied (j : ℕ) (h:j<n):C.tape dst j 1=true:=by rw [dest];simp [clean,RawWriter.sourceCell,Fields.word,h]
  have end_:C.tape dst n 1=false:=by rw [dest];simp [clean,RawWriter.sourceCell,Fields.word]
  dsimp only
  rw [initial C src dst a b,scan C src dst sep n occupied]
  exact ⟨stopped C src dst n end_,by simp [frame],output C src dst xs n le source dest⟩

end Paper7.CircuitLanguages.Relativized.Overlay
#print axioms Paper7.CircuitLanguages.Relativized.Overlay.executed


