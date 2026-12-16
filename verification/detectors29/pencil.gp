\\ Universal detector. Based on the exact six-letter action in
\\ sym5-fano-selmer/verification/graph-two-traces-71.gp.
compose(g,h) = vector(6,i,g[h[i]]);
inverse(g) = vecsort(g,,1);
act(g) = matrix(5,5,i,j,(g[j]==i)-(g[6]==i));
check(b,s) = if(!b,error(s));
central(g) = (g==unitperm) - (1+5*(sum(i=1,6,g[i]==i)-1))/60;
exterior(a,idx) = matrix(#idx,#idx,i,j,matdet(vecextract(a,idx[i],idx[j])));
wedges(n) = { my(out=List()); forvec(v=vector(n,i,[1,5]),listput(out,v),2); Vec(out) };
inversion_sign(w) = (-1)^sum(i=1,#w,sum(j=i+1,#w,w[i]>w[j]));
\\ Each oriented pair has coefficients -1 for x,y and q for y,x.
\\ Reversing both pair signs leaves the doubled contraction unchanged.
oriented_graph(q,triples,pairs) = {
  my(result=matrix(#triples,#pairs));
  for(k=0,5!-1,
    my(perm=numtoperm(5,k),orientation=inversion_sign(perm));
    for(first=0,1,for(second=0,1,
      my(word=[perm[1]+5*first,perm[2]+5*(1-first),
               perm[3]+5*second,perm[4]+5*(1-second),perm[5]]);
      my(xs=vecsort(select(x->x<=5,word)),ys=vecsort(select(x->x>5,word)));
      my(row=setsearch(triples,xs),col=setsearch(pairs,vector(2,j,ys[j]-5)));
      result[row,col]+=orientation*inversion_sign(word)*if(first,q,-1)*if(second,q,-1))));
  result/5!;
}
verify_graph() = {
my(q='z); unitperm=[1,2,3,4,5,6];
axes=[5,0,1,4,2,3]; groupList=List();
forvec(v=vector(4,i,[0,4]),
  if((v[1]*v[4]-v[2]*v[3])%5==1,
    listput(groupList,vector(6,i,
      my(pt=axes[i],num,den,image);
      if(pt==5,num=v[1];den=v[3],num=v[1]*pt+v[2];den=v[3]*pt+v[4]);
      image=if(den%5,lift(Mod(num,5)/den),5);
      select(j->axes[j]==image,[1,2,3,4,5,6])[1]))));
group=Set(Vec(groupList)); check(#group==60,"group order");
sources=[[1,2,4,3,6,5],[1,2,4,3,6,5],[1,3,5,2,6,4],[1,5,6,3,4,2],[2,3,1,6,4,5]]; slots=[1,3,1,1,1];
pairs=wedges(2); triples=wedges(3); check(#pairs==10 && #triples==10,"coordinates");
inverseGram=(matid(5)-matrix(5,5,i,j,1)/6);
shuffle=matrix(10,10,i,j,
  my(w=concat(triples[i],pairs[j]));
  if(#Set(w)==5,(-1)^sum(a=1,5,sum(b=a+1,5,w[a]>w[b])),0));
eqs=matrix(400,5); for(s=1,5, rawTest=matrix(5,60); tensor=matrix(10,10);
  my(g=sources[s],w=slots[s]);
  for(n=1,60,
    my(h=group[n],weight=central(compose(inverse(g),h)),action=act(inverse(h)));
    rawTest[w,n]+=(h==g)-weight;
    my(mixed=q*inverseGram*action~+action*inverseGram, minors=exterior(mixed,pairs));
    for(i=1,10,
      my(t=triples[i],pos=setsearch(t,w));
      if(pos,
        my(other=select(a->a!=w,t));
        tensor[i,] -= weight*(-1)^(pos-1)*minors[setsearch(pairs,other),])));
rawAverage=matrix(5,60); tensorAverage=matrix(10,10);
for(n=1,60,
  my(g=group[n],action=act(g),inv=inverse(g));
  tensorAverage+=exterior(action,triples)*tensor*exterior(action,pairs)~;
  for(j=1,60,
    my(dest=setsearch(group,compose(compose(g,group[j]),inv)));
    rawAverage[,dest]+=action*rawTest[,j]));

eqs[,s]=concat(concat(Vec(rawAverage)),concat(Vec(tensorAverage))););
my(U=[0,-2,0;0,1,5;-1,1,1;1,1,-1;3,0,2]);
my(C=eqs[1..300,], A=eqs[301..400,], f=(q-1)^2, g=q^2+q+1, d=3*q^2+4*q+3);
check(C*U==0,"each raw test is unchanged by central projection");
check(matdet(vecextract(C,[6,8],[1,2]))==1/3,"omitted directions");
check(matdet(U[3..5,])==-10,"independence");
my(X=A*U*matdiagonal([1/f,1/g,1/d]));
check(subst(X,q,0)==X,"constant outputs");
X=subst(X,q,0);
my(W=vecextract(X,[1,5,10],[1,2,3]));
check(W==[-2,0,-16;-1,-16,-8;-30,-16,0],"three coordinates");
my(G=oriented_graph(q,triples,pairs));
check(G==f*shuffle/10,"oriented graph");
check(-8*X[,1]+X[,3]==240*concat(Vec(shuffle)),"graph decomposition");
my(H=[0,f,5*q^2+6*q+5,-5*q^2-6*q-5,-14*q^2-20*q-14]~);
check(C*H==0 && A*H==480*d*concat(Vec(G)),"closed reconstruction");
print("input minor ",matdet(U[3..5,])," output minor ",matdet(W));
print("raw projection and diagonal form pass, all 300 + 100 coordinates");
for(i=1,4,my(p=[23,97,71,971][i],l=[7,7,29,29][i],r=Mod(p,l));
  print(p," mod ",l," unit row ",lift(subst(H,q,r)/(8*subst(d,q,r)))));
}
verify_graph()
