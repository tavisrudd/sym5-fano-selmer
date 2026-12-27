\\ Independent public implementation of the line protocol for 176c2.
E = ellinit([0,-1,0,-77,289]);
P = readvec(getenv("TRACE_PRIMES"));
for(i=1,#P,print(P[i]," ",ellap(E,P[i])))
quit
