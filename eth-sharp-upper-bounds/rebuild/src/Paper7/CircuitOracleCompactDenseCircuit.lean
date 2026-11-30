import Paper7.CircuitOracleCompactDenseIndex

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Gates

def dense (c : Circuit w):Circuit (names c).length:=
  ⟨c.gates,Coordinates.table (names c) c.table (fun i h=>(same_names c i).mpr (List.mem_dedup.mpr (List.mem_append_left _ h))),
    CircuitEncoding.renameInput (names c) c.output (fun i eq=>(same_names c i).mpr (List.mem_dedup.mpr
      (List.mem_append_right _ (by rw [eq];simp [CircuitEncoding.outputNames]))))⟩

theorem value (c : Circuit w) (A : Word→Bool) (x : Fin w→Bool):(dense c).value A (x∘(names c).get)=c.value A x:=by
  obtain ⟨n,p,o⟩:=c
  cases o with
  | inl i=>exact congrArg x (CircuitEncoding.decoded ..)
  | inr j=>exact congrFun (Coordinates.table_value _ _ _ _ _) j

def split (D : List (Fin w)) (unique:D.Nodup) (f : (Fin w→Bool)→Bool) (g : (Fin D.length→Bool)→Bool)
    (preserved:∀x,g (x∘D.get)=f x):
    {x // f x=true} ≃ {y // g y=true} × ({i : Fin w // i∉D}→Bool) where
  toFun x:=(⟨x.val∘D.get,(preserved x.val).trans x.property⟩,fun j=>x.val j.val)
  invFun z:=
    let x:=CircuitEncoding.merge D z.1.val z.2
    ⟨x,by
      have collapse:x∘D.get=z.1.val:=funext (CircuitEncoding.merge_used D unique z.1.val z.2)
      rw [←preserved x,collapse];exact z.1.property⟩
  left_inv x:=Subtype.ext (CircuitEncoding.merge_parts D x.val)
  right_inv z:=Prod.ext (Subtype.ext (funext (CircuitEncoding.merge_used D unique z.1.val z.2)))
    (funext (CircuitEncoding.merge_unused D z.1.val z.2))

def decomposed (c : Circuit w) (A : Word→Bool):
    Coordinates.Accept c A ≃ Coordinates.Accept (dense c) A × ({i : Fin w // i∉names c}→Bool):=
  split (names c) (nodup c) (c.value A) ((dense c).value A) (value c A)

theorem count (c : Circuit w) (A : Word→Bool):Nat.card (Coordinates.Accept c A)=
    Nat.card (Coordinates.Accept (dense c) A)*2^(w-(names c).length):=by
  classical
  have free:Nat.card {i : Fin w // i∉names c}=w-(names c).length:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin,
      Fintype.card_congr (CircuitEncoding.usedEquiv (names c) (nodup c)),Fintype.card_fin]
  rw [Nat.card_congr (decomposed c A),Nat.card_prod,Nat.card_fun,free,
    show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card,Fintype.card_bool]]

theorem bounded (c : Circuit w):(names c).length≤(File.write (dense c)).length:=by
  let C:=dense c
  have n:Coordinates.portCount C.table=Coordinates.portCount c.table:=Coordinates.same_ports ..
  have space:=Coordinates.port_file (CircuitEncoding.Code.width (names c).length C.gates) C.table
  have cost: (names c).length≤Coordinates.portCount c.table+1:=(equivalent c).length_eq.trans_le (Coordinates.dict_fit c)
  change _≤(File.write C).length
  simp only [File.write,List.length_append,Fields.unary,List.length_cons,List.length_nil,List.length_replicate]
  omega

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.count
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.bounded



