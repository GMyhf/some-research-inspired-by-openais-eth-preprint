import Paper7.CircuitOracleCompactDictionary

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Gates Counter.MarkScan

def reps (C : Circuit w):=positions (memory (entries C)) (CircuitEncoding.Code.width w C.gates) (entries C).length
def originalName (C : Circuit w) (p : {j // j∈reps C}):Fin w:=
  ⟨num (memory (entries C)) p.val (CircuitEncoding.Code.width w C.gates),
    ((member ..).mp p.property).2.2.1.trans_eq (header_value C)⟩
def names (C : Circuit w):=(reps C).attach.map (originalName C)

theorem original_injective (C : Circuit w):Function.Injective (originalName C):=by
  intro p q eq
  apply Subtype.ext
  exact distinct _ _ _ _ ((member ..).mp p.property).2 ((member ..).mp q.property).2 (congrArg Fin.val eq)
theorem nodup (C : Circuit w):(names C).Nodup:=by
  have h:(reps C).Nodup:=List.Nodup.filter _ List.nodup_range
  exact (List.nodup_attach.mpr h).map (original_injective C)
theorem same_names (C : Circuit w) (i : Fin w):i∈names C↔i∈Coordinates.dict C:=by
  have e:i∈Coordinates.dict C↔∃p∈reps C,num (memory (entries C)) p (CircuitEncoding.Code.width w C.gates)=i.val:=used C i
  rw [e]
  constructor
  · intro h
    obtain ⟨p,_,eq⟩:=List.mem_map.mp h
    exact ⟨p.val,p.property,congrArg Fin.val eq⟩
  · rintro ⟨p,h,num_⟩
    exact List.mem_map.mpr ⟨⟨p,h⟩,List.mem_attach ..,Fin.ext num_⟩
theorem equivalent (C : Circuit w):(names C).Perm (Coordinates.dict C):=
  (List.perm_ext_iff_of_nodup (nodup C) (List.nodup_dedup _)).mpr (same_names C)
theorem size_eq (C : Circuit w):(names C).length=CompactRank.count (flag (memory (entries C)) (CircuitEncoding.Code.width w C.gates)) (entries C).length:=by
  simpa only [names,List.length_map,List.length_attach] using size (memory (entries C)) (CircuitEncoding.Code.width w C.gates) (entries C).length

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.equivalent

