import Paper7.AlgebraPermissionExposedFramedFile

/-! Replacing an equal-sized prefix of a protected output preserves
the entire suffix and all cells outside the record. -/
namespace Paper7.PermissionExposedFrameMemory
open PermissionExposedWriting NativeBinary

theorem replaceFront (cap a:ℕ) (x y z:List Bool) (m mid out:ℤ→Bool) (same:x.length=z.length)
    (room:a+(x++y).length≤cap) (before:Writes cap a (x++y) m mid) (head:Writes cap a z mid out):
    Writes cap a (z++y) m out:=by
  obtain ⟨_,suf⟩:=view_split mid a x y before.1
  have rest:view out (a+z.length) y.length=view mid (a+x.length) y.length:=by
    rw [←same,view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    apply head.2
    · rw [List.length_append] at room;have:=i.isLt;omega
    · right;omega
  constructor
  · rw [List.length_append,view_append,head.1,rest,suf]
  · intro i hi outside
    rw [List.length_append] at outside
    have h:=head.2 i hi (by rcases outside with low|high;exact .inl low;right;omega)
    apply h.trans (before.2 i hi ?_);rwa [List.length_append,same]

theorem pad_read {n cap a:ℕ} {xs:List Bool} {b:Bool} {m out:ℤ→Bool}
    (h:Writes cap a (PermissionExposedSentinel.pad xs n b) m out) (j:ℕ) (hj:j<n):
    out (a+j:ℕ)=xs[j]?.getD b:=by
  let J:Fin (PermissionExposedSentinel.pad xs n b).length:=⟨j,by rwa [PermissionExposedSentinel.pad_length]⟩
  have eq:=PermissionExposedSentinel.read h J
  simpa only [PermissionExposedSentinel.pad,Fin.getElem_fin,List.getElem_ofFn,J,Fin.val_mk] using eq

#print axioms replaceFront
end Paper7.PermissionExposedFrameMemory
