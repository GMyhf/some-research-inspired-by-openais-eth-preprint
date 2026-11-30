import Paper7.NativeDfsVertexExecution
/-! The archive lookup and both complete reply formats charge a
fixed polynomial in this actual leaf source. A packet's enumeration
factor and the original external time remain separate. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem metadata_bounds (m:Metadata) (b:Bool):let n:=(m.file b).length
    m.p≤n ∧ m.ell≤n ∧ m.e≤n ∧ m.request.length≤n:=by
  simp only [Metadata.file,Metadata.record,Metadata.fields,Metadata.work,Metadata.request,Product.pair_size,
    tally,List.length_replicate,List.length_cons]
  omega

theorem reply_bounds (j:Job):let n:=(source j).length+1
    (returned j).length≤n^3 ∧ (metadata j).request.length≤n:=by
  cases j with
  | inl a=>
    let n:=(a.metadata.file false).length+1
    obtain ⟨p,l,_,req⟩:=metadata_bounds a.metadata false
    have h:a.ell*a.p≤n*n:=Nat.mul_le_mul (l.trans (Nat.le_succ _)) (p.trans (Nat.le_succ _))
    have h3:n*n≤n*n*n:=Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    exact ⟨(PermissionCoordinateInput.bytes ..).le.trans (by rw [pow_succ,pow_two];exact h.trans h3),req.trans (Nat.le_succ _)⟩
  | inr a=>
    let n:=(a.metadata.file true).length+1
    obtain ⟨p,l,e,req⟩:=metadata_bounds a.metadata true
    have h:(a.ell*(a.n+1))*a.p≤(n*n)*n:=Nat.mul_le_mul (Nat.mul_le_mul (l.trans (Nat.le_succ _)) (e.trans (Nat.le_succ _))) (p.trans (Nat.le_succ _))
    exact ⟨(PermissionCoordinateInput.bytes ..).le.trans (by rw [pow_succ,pow_two];exact h),req.trans (Nat.le_succ _)⟩

theorem archive_source:∃A e:ℕ,∀v:Read,v.bytes+1≤A*(v.r.leaf.source.length+1)^e:=by
  obtain ⟨B,k,ask⟩:=OwnerFile.request.size_bound
  obtain ⟨H,j,find_⟩:=LocalCall.lookup.size_bound
  let host:=fun n=>B*(7*(n+1))^k
  let job:=fun n=>H*(host n+1)^j
  have ph:PolyBound host:=by
    unfold host;repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  have pj:PolyBound job:=by
    unfold job;repeat' first|exact ph|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  have fee:PolyBound (fun n=>host n+job n+(job n+1)^3+(job n+1)+1):=by
    repeat' first|exact ph|exact pj|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨C,e,?_⟩;intro v
  let n:=v.r.leaf.source.length
  have ext:=Bare.source_extent v.r.leaf
  change v.r.geom.file.length+v.r.node.scale+v.r.node.p+v.r.node.ell+(v.r.node.graph.V+v.r.node.graph.H)+v.r.node.graph.E≤n at ext
  have i:=v.vertex.isLt
  have qs:v.q.source.length+1≤7*(n+1):=by
    change (Files.pair (Files.pair v.r.geom.file (List.ofFn v.spin)) (tally v.vertex.val)).length+1≤_
    rw [Product.pair_size,Product.pair_size,List.length_ofFn];simp only [tally,List.length_replicate];omega
  have word:v.q.word.length≤host n:=(ask v.q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qs _))
  have found:=find_ v.seen
  rw [v.seen_source] at found
  have bytes_:(source v.seen.site).length≤job n:=found.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right word 1) _))
  have bounds:=reply_bounds v.seen.site
  have out:=(bounds.1).trans (Nat.pow_le_pow_left (Nat.add_le_add_right bytes_ 1) 3)
  have req:=bounds.2.trans (Nat.add_le_add_right bytes_ 1)
  have pay:host n+job n+(job n+1)^3+(job n+1)+1≤C*(n+1)^e:=pays n
  change v.q.word.length+(source v.seen.site).length+(returned v.seen.site).length+(metadata v.seen.site).request.length+1≤C*(n+1)^e
  omega

theorem vertex_uniform (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(v:Read) (T W:ℕ),
    v.h.valid D d T W→let P:=C*(v.r.leaf.source.length+1)^e
    ∃u≤(v.traffic+1)*P+T,FileCall.Returns Z o (Fields.word v.q.word) (Fields.word v.display) u (P+W):=by
  obtain ⟨Z,o,A,a,run_⟩:=vertex_device D d
  obtain ⟨B,b,chunk⟩:=archive_source
  have fee:PolyBound (fun n=>A*(B*(n+1)^b)^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro v T W valid
  obtain ⟨t,ht,go⟩:=run_ v T W valid
  have limit: A*(v.bytes+1)^a≤C*(v.r.leaf.source.length+1)^e:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (chunk v) a)).trans (pays _)
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ limit) T),space_mono go (Nat.add_le_add_right limit W)⟩
end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.vertex_uniform
